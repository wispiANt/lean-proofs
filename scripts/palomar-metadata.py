#!/usr/bin/env python3
"""Run Palomar's pinned metadata loader on one formalization.yaml.

Usage: python3 -I scripts/palomar-metadata.py <PalomarSubmission checkout> <formalization.yaml>
Run with -I so only the trusted checkout root is added to the import path.
Any loader exception propagates and fails the run.
"""
import sys
from pathlib import Path

root, metadata = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
sys.path.insert(0, str(root))
from scripts.submission_contract import load_formalization_metadata  # noqa: E402

load_formalization_metadata(metadata)
print(f"{metadata}: accepted by Palomar's metadata loader")
