#!/usr/bin/env python3
"""Check that every folder the list job selected got a proof job that finished every step.

Usage: check-all-checked.py <evidence-dir>, with LIST_RESULT, PROOF_RESULT, FOLDERS,
SHA, RUN_ID and GITHUB_RUN_ATTEMPT in the environment. Each proof job uploads one artifact
evidence-<attempt>-<folder> holding a file named after its folder, containing
"<sha> <run id> <attempt> <folder>", after its last check. Only the current attempt
counts, so a retry must re-run all jobs.
"""
import json
import os
import re
import sys
from pathlib import Path

SAFE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")


def fail(message: str) -> int:
    print(f"error: {message}", file=sys.stderr)
    return 1


def main() -> int:
    env = os.environ
    if env.get("LIST_RESULT") != "success":
        return fail(f"list job result is {env.get('LIST_RESULT')!r}, not success")
    try:
        folders = json.loads(env.get("FOLDERS", ""))
    except json.JSONDecodeError:
        return fail(f"list output is not JSON: {env.get('FOLDERS')!r}")
    if not isinstance(folders, list) or not all(
        isinstance(f, str) and SAFE.fullmatch(f) for f in folders
    ):
        return fail(f"list output is not a list of safe folder names: {folders!r}")
    if len(set(folders)) != len(folders):
        return fail(f"list output repeats a folder: {folders!r}")
    proof = env.get("PROOF_RESULT")
    if not folders:
        if proof != "skipped":
            return fail(f"no folder selected but proof result is {proof!r}")
        print("No proof folder changed; nothing to check.")
        return 0
    if proof != "success":
        return fail(f"proof result is {proof!r}, not success")
    evidence = Path(sys.argv[1])
    attempt = env["GITHUB_RUN_ATTEMPT"]
    prefix = f"evidence-{attempt}-"
    found = set()
    if evidence.is_dir():
        for item in evidence.iterdir():
            folder = item.name.removeprefix(prefix)
            if (not item.name.startswith(prefix) or folder not in folders
                    or not item.is_dir() or item.is_symlink()
                    or list(item.iterdir()) != [item / folder]
                    or not (item / folder).is_file() or (item / folder).is_symlink()):
                return fail(f"unexpected evidence {item.name!r}")
            found.add(folder)
    problems = [f"no marker for {f}" for f in sorted(set(folders) - found)]
    for folder in sorted(found):
        expected = f"{env['SHA']} {env['RUN_ID']} {attempt} {folder}"
        actual = (evidence / (prefix + folder) / folder).read_text(encoding="utf-8").strip()
        if actual != expected:
            problems.append(f"stale marker for {folder}: {actual!r}, expected {expected!r}")
    if problems:
        if attempt != "1" and set(folders) - found:
            problems.append('Choose "Re-run all jobs"; only this attempt\'s markers count.')
        return fail("; ".join(problems))
    print(f"All {len(folders)} selected folders were checked: {', '.join(folders)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
