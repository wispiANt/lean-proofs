"""Run with python3 scripts/test-check-all-checked.py."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class Coverage(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def marker(self, folder, attempt=1, flat=False):
        name = f"evidence-{attempt}-{folder}"
        path = self.root / name if flat else self.root / name / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(f"abc 42 {attempt} {folder}\n")
        return path

    def check(self, folders, ok=True, **changes):
        env = dict(os.environ, SHA="abc", RUN_ID="42", GITHUB_RUN_ATTEMPT="2",
                   FOLDERS=json.dumps(folders), LIST_RESULT="success", PROOF_RESULT="success")
        env.update(changes)
        script = Path(__file__).with_name("check-all-checked.py")
        run = subprocess.run([sys.executable, script, self.root], env=env,
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0 if ok else 1, run.stdout + run.stderr)

    def test_failed_only_retry(self):
        folders = [f"pkg-{i}" for i in range(96)]
        for folder in folders[:-1]:
            self.marker(folder)
        self.check(folders, False)
        self.marker(folders[-1], 2)
        self.check(folders)
        self.check(folders, False, GITHUB_RUN_ATTEMPT="1")
        self.check(folders, False, PROOF_RESULT="failure")
        self.check(folders, False, PROOF_RESULT="cancelled")
        self.check(folders, False, LIST_RESULT="failure")

    def test_single_download_and_gate_only_retry(self):
        self.marker("one", flat=True)
        self.check(["one"], GITHUB_RUN_ATTEMPT="1")
        self.check(["one"])
        self.check(["one"], False, RUN_ID="43")
        self.check(["one"], False, SHA="def")
        self.check(["two"], False)
        self.check(["one", "one"], False)

    def test_repeated_folder(self):
        old = self.marker("one")
        new = self.marker("one", 2)
        self.check(["one"])
        new.write_bytes(old.read_bytes())
        self.check(["one"], False)
        new.unlink()
        new.symlink_to(old)
        self.check(["one"], False)

    def test_empty(self):
        self.check([], PROOF_RESULT="skipped")
        self.check([], False)


if __name__ == "__main__":
    unittest.main()
