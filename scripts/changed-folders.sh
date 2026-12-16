#!/usr/bin/env bash
set -euo pipefail
exec python3 -I - "${1:-}" <<'PY'
import json, re, subprocess, sys

def git(*args):
    return subprocess.check_output(["git", *args])

def tree(ref):
    entries = {}
    for record in git("ls-tree", "-rz", ref).split(b"\0")[:-1]:
        meta, path = record.split(b"\t", 1)
        entries[path] = meta
    return entries

base = sys.argv[1]
known = bool(re.fullmatch("[a-fA-F0-9]{40}", base)) and not subprocess.run(
    ["git", "cat-file", "-e", base + "^{commit}"], stderr=subprocess.DEVNULL
).returncode
head = tree("HEAD")
old = tree(base) if known else {}
shared = {b"scripts", b".github"}
roots = set()
for path, meta in head.items():
    top, sep, rest = path.partition(b"/")
    if meta.startswith((b"120000 ", b"160000 ")):
        raise SystemExit(f"unsupported link or gitlink {path!r}")
    if not sep or top in shared:
        continue
    if not re.fullmatch(rb"[A-Za-z0-9][A-Za-z0-9._-]*", top):
        raise SystemExit(f"unsafe folder {top!r}")
    if top + b"/lakefile.toml" not in head:
        raise SystemExit(f"error: {top.decode()} changed but has no tracked lakefile.toml at HEAD")
    roots.add(top)
for name in {p.split(b"/")[0] for p in old if p.endswith(b"/lakefile.toml") and p.count(b"/")==1} - roots:
    print(f"note: proof folder {name.decode('ascii', 'backslashreplace')} was removed; nothing to check", file=sys.stderr)
def common(p):
    return (p.startswith(b"scripts/") and not p.endswith(b".md")) or p.startswith(b".github/workflows/")
def expected(paths):
    if not known or any(map(common, paths)):
        return roots
    return roots & {p.split(b"/")[0] for p in paths if b"/" in p}
diff = git("diff", "--no-renames", "--name-only", "-z", base, "HEAD", "--").split(b"\0")[:-1] if known else []
pick = expected(diff)
delta = {p for p in head.keys() | old.keys() if head.get(p) != old.get(p)}
audit = roots if not known or any(map(common, delta)) else {
    r for r in roots if any(p.startswith(r+b"/") for p in delta)}
if pick != audit:
    raise SystemExit("selection differs from tracked tree changes")
print("folders=" + json.dumps(sorted(r.decode() for r in pick), separators=(",", ":")))
PY
