#!/usr/bin/env bash
# Emit the proof folders changed since BASE, or all if the base is unknown
# or a shared checker (anything under scripts/ or .github/) changed.
# Package roots are tracked top-level folders with a lakefile.toml. A change in
# a top-level folder that is not a package at HEAD fails, unless the whole
# folder was removed. Root-level files alone select nothing.
set -euo pipefail
roots() { git ls-tree -r -z --name-only "$1" | tr '\0' '\n' | sed -n 's#^\([^/]*\)/lakefile\.toml$#\1#p'; }
head_roots=$(roots HEAD)
while IFS= read -r folder; do
  [ -n "$folder" ] || continue
  if ! [[ $folder =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || [ -L "$folder" ]; then
    echo "error: unsafe proof folder name or symlink: $folder" >&2
    exit 1
  fi
done <<<"$head_roots"
json() { jq -R 'select(. != "")' | jq -sc .; }
all=$(printf '%s\n' "$head_roots" | json)
base=${1:-}
if [ -z "$base" ] || ! git cat-file -e "$base^{commit}" 2>/dev/null; then
  printf 'folders=%s\n' "$all"
  exit 0
fi
changed=$(git diff --no-renames --name-only -z "$base" HEAD -- | tr '\0' '\n')
if grep -qE '^(scripts|\.github)/' <<<"$changed"; then
  printf 'folders=%s\n' "$all"
  exit 0
fi
base_roots=$(roots "$base")
pick=()
while IFS= read -r top; do
  [ -n "$top" ] || continue
  if grep -qxF "$top" <<<"$head_roots"; then
    pick+=("$top")
  elif [ -n "$(git ls-tree --name-only HEAD -- "$top")" ]; then
    echo "error: $top changed but has no tracked lakefile.toml at HEAD" >&2
    exit 1
  elif grep -qxF "$top" <<<"$base_roots"; then
    echo "note: proof folder $top was removed; nothing to check" >&2
  fi
done < <(sed -n 's#^\([^/]*\)/.*#\1#p' <<<"$changed" | sort -u)
printf 'folders=%s\n' "$(printf '%s\n' "${pick[@]}" | json)"
