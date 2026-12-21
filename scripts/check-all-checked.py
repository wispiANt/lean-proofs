#!/usr/bin/env python3
"""Check that every folder the list job selected got a proof job that finished every step.

Usage: check-all-checked.py <evidence-dir>, with LIST_RESULT, PROOF_RESULT, FOLDERS,
SHA, RUN_ID and GITHUB_RUN_ATTEMPT in the environment. Each proof job uploads one artifact
evidence-<attempt>-<folder> holding a file of the same name, containing
"<sha> <run id> <attempt> <folder>", after its last check. Retries may reuse
successful checks from the same workflow run and SHA. Validate every copy.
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
    attempt = int(env["GITHUB_RUN_ATTEMPT"])
    found = set()
    if not evidence.is_dir() or evidence.is_symlink():
        return fail("missing or invalid evidence directory")
    items = list(evidence.iterdir())
    for item in items:
        match = re.fullmatch(r"evidence-([1-9][0-9]*)-(.+)", item.name)
        if not match or match[2] not in folders or int(match[1]) > attempt:
            return fail(f"unexpected evidence {item.name!r}")
        number, folder = match.groups()
        # download-artifact extracts a single matching artifact directly into
        # the destination, but creates one directory per artifact for multiple.
        marker = item
        if item.is_symlink():
            return fail(f"unexpected link {item.name!r}")
        if item.is_dir():
            marker = item / item.name
            if list(item.iterdir()) != [marker]:
                return fail(f"unexpected contents of {item.name!r}")
        elif len(items) != 1:
            return fail(f"unexpected loose file {item.name!r}")
        expected = f"{env['SHA']} {env['RUN_ID']} {number} {folder}\n".encode()
        if marker.is_symlink() or not marker.is_file() or marker.read_bytes() != expected:
            return fail(f"invalid marker for {folder} from attempt {number}")
        found.add(folder)
    missing = sorted(set(folders) - found)
    if missing:
        return fail(f"missing evidence for {', '.join(missing)}")
    print(f"All {len(folders)} selected folders were checked: {', '.join(folders)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
