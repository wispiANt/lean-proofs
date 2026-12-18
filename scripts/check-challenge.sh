#!/usr/bin/env bash
# Run after "lake exe cache get". Lake's project path can hide local imports
# that Palomar cannot resolve when compiling the Challenge independently.
set -euo pipefail
cd -- "${1:?usage: check-challenge.sh <project directory>}"

# All projects here use the same entry point. Fail closed if that changes.
python3 -I - <<'PYTHON'
import json
with open("comparator.json", encoding="utf-8") as config:
    if json.load(config)["challenge_module"] != "Challenge":
        raise SystemExit("Expected comparator.json to select Challenge.lean")
PYTHON

# Use the project's toolchain, but only the compiled Mathlib dependencies.
# Do not inherit LEAN_PATH or include the project's own .lake/build.
unset LEAN_PATH LEAN_SRC_PATH
prefix=$(lean --print-prefix)
paths="$prefix/lib/lean"
for package in aesop batteries importGraph LeanSearchClient mathlib plausible proofwidgets Qq; do
  lib="$PWD/.lake/packages/$package/.lake/build/lib/lean"
  if [[ -d "$lib" ]]; then
    paths+=":$lib"
  fi
done

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
LEAN_PATH="$paths" "$prefix/bin/lean" -o "$scratch/Challenge.olean" Challenge.lean
