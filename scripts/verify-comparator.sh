#!/usr/bin/env bash
set -euo pipefail

# Judge Solution against Challenge the way Palomar does: with the `lake
# comparator` that ships in this project's own toolchain, replaying the proof
# through Lean's kernel and the toolchain's bundled independent kernels
# (con-ron and NanoDa when bundled). Every checker
# comes from `lean-toolchain`, which Palomar requires to be v4.35.0-rc2 or
# later.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
# Usage: verify-comparator.sh <proof-folder>  (one Lake project per folder)
cd "$repository_root/${1:?usage: verify-comparator.sh <proof-folder>}"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

# Palomar ignores `enable_nanoda` and rejects `external_kernels` in a submitted
# comparator.json: it registers the toolchain's bundled kernels itself. This
# generated copy does the same, so the local check judges as the registry does.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 -I - comparator.json "$config" "$prefix" "$toolchain" <<'PY'
import json
import os
import pathlib
import re
import sys

source, destination, prefix, toolchain = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "con-ron": [f"{prefix}/bin/con-ron"],
}
# PalomarSubmission e6254aed, toolchain_tools. Lean dropped NanoDa at 4.38.0-rc1.
nanoda = pathlib.Path(prefix) / "bin" / "nanoda_bin"
version = re.fullmatch(r"leanprover/lean4:v(\d+)\.(\d+)\.(\d+)(?:-rc([1-9]\d*))?", toolchain)
if nanoda.is_symlink() or nanoda.exists():
    if nanoda.is_symlink() or not nanoda.is_file() or not os.access(nanoda, os.X_OK):
        sys.exit("error: unusable bundled nanoda_bin")
    config["external_kernels"]["nanoda"] = [str(nanoda)]
elif not version or tuple(map(int, version.groups()[:3])) < (4, 38, 0):
    sys.exit("error: required nanoda_bin missing")
else:
    print(f"NanoDa skipped (not bundled in {toolchain})", flush=True)
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

# A project without dependencies has no Mathlib cache executable.
packages=$(python3 -I -c 'import json; print(len(json.load(open("lake-manifest.json"))["packages"]))')
if (( packages > 0 )); then
  lake exe cache get
fi
lake comparator --config "$config"
