#!/usr/bin/env bash
# Print folders=<JSON list> of the proof folders to check: those changed since
# BASE ($1), or every folder when BASE is missing or unknown, or a checking script changed.
set -euo pipefail
all=$(ls -d */lakefile.toml | xargs -n1 dirname)
base=${1:-}
if [ -n "$base" ] && git cat-file -e "$base^{commit}" 2>/dev/null; then
  changed=$(git diff --name-only "$base" HEAD)
  if grep -qE '^scripts/(verify-comparator\.sh|validate-formalization\.rb)$' <<<"$changed"; then
    pick=$all
  else
    pick=$(for f in $all; do if grep -q "^$f/" <<<"$changed"; then echo "$f"; fi; done)
  fi
else
  pick=$all
fi
echo "folders=$(printf '%s\n' $pick | sed '/^$/d' | jq -R . | jq -sc .)"
