#!/usr/bin/env python3
"""Run Palomar's pinned metadata loader on one formalization.yaml.

Usage: python3 -I scripts/palomar-metadata.py <PalomarSubmission checkout> <formalization.yaml>
Use -I to isolate imports. Load the pinned contract before adding the local checks.
Any loader exception propagates and fails the run.
"""
import sys
from pathlib import Path

root, metadata = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
sys.path.insert(0, str(root))
from scripts.submission_contract import load_formalization_metadata  # noqa: E402

data = load_formalization_metadata(metadata)
sys.path.insert(0, str(Path(__file__).resolve().parent))
from metadata_checks import check_people  # noqa: E402

try:
    check_people(data)
except ValueError as error:
    sys.exit(f"{metadata}: {error}")
print(f"{metadata}: accepted by Palomar's metadata loader")
