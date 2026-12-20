#!/usr/bin/env bash
# Run after fetching the Mathlib cache where applicable. Lake's project path can hide local imports
# that Palomar cannot resolve when compiling the Challenge independently.
set -euo pipefail
cd -- "${1:?usage: check-challenge.sh <project directory>}"

# Check both entry points against the actual dependency checkouts before
# restricting LEAN_PATH for the independent statement compilation.
challenge=$(python3 -I - <<'PYTHON'
import json
import re
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
manifest = json.loads(Path("lake-manifest.json").read_text())
packages = Path(manifest["packagesDir"])
for role in ("challenge_module", "solution_module"):
    name = config[role]
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise SystemExit(f"Invalid top-level module for {role}: {name!r}")
    if not Path(f"{name}.lean").is_file():
        raise SystemExit(f"Missing local source for {role}: {name}.lean")
    for package in manifest["packages"]:
        dep = packages / package["name"] / (package.get("subDir") or "")
        if not dep.is_dir():
            raise SystemExit(f"Missing dependency checkout: {dep}")
        if (dep / name).is_dir() or (dep / f"{name}.lean").is_file():
            raise SystemExit(f"{role} {name} conflicts with dependency {dep}. Rename the local module.")
if config["challenge_module"] == config["solution_module"]:
    raise SystemExit("Challenge and solution modules must be distinct")
print(config["challenge_module"])
PYTHON
)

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
LEAN_PATH="$paths" "$prefix/bin/lean" -o "$scratch/$challenge.olean" "$challenge.lean"
