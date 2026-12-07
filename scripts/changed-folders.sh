#!/usr/bin/env bash
# Emit the proof folders changed since BASE, or all if the base is unknown
# or a shared checker changed.
set -euo pipefail
all=$(ls -d */lakefile.toml | xargs -n1 dirname | jq -R . | jq -sc .)
base=${1:-}
if [ -n "$base" ] && git cat-file -e "$base^{commit}" 2>/dev/null; then
  pick=$(git diff --no-renames --name-only -z "$base" HEAD -- |
    jq -Rsc --argjson all "$all" '
      split("\u0000") as $paths
      | if any($paths[]; . == "scripts/verify-comparator.sh" or . == "scripts/validate-formalization.rb")
        then $all
        else ($paths | map(split("/")[0])) as $changed
        | $all | map(select(. as $folder | $changed | index($folder) != null))
        end')
else
  pick=$all
fi
printf 'folders=%s\n' "$pick"
