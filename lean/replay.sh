#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
mapfile -t modules < modules.txt
for m in "${modules[@]}"; do [[ $m =~ ^[A-Za-z][A-Za-z0-9_]*$ ]] || exit 1; done
diff -u <(printf '%s.lean\n' "${modules[@]}" | sort) <(printf '%s\n' *.lean | sort)
diff -u <({ printf '%s.lean\n' "${modules[@]}"; printf '%s\n' modules.txt replay.ps1 replay.sh; } | sort) \
        <(cut -c 67- source-sha256.txt | sort)
sha256sum --check --strict --status source-sha256.txt
version=$(lean --version)
[[ $version == 'Lean (version 4.19.0,'* ]] || { echo "Lean 4.19.0 required. Got $version" >&2; exit 1; }
echo "$version"
echo "SHA-256 verified for $(("${#modules[@]}" + 3)) inputs."
echo 'Cold build with a new empty import directory.'
root=$PWD
stage=$(mktemp -d "$root/.replay-XXXXXXXX")
cleanup() {
  cd "$root"
  for m in "${modules[@]}"; do rm -f -- "$stage/$m.lean" "$stage/$m.olean"; done
  rmdir -- "$stage"
}
trap cleanup EXIT
cd "$stage"
export LEAN_PATH=.
count=0
for m in "${modules[@]}"; do
  src="$m.lean"
  cp -- "$root/$src" .
  sha256sum --check --strict --status <(grep -F "  $src" "$root/source-sha256.txt")
  if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b' "$src"; then exit 1; fi
  declared=$(awk '/^theorem / {print $2}' "$src" | sort)
  expected=$(awk '/^#print axioms / {print $3}' "$src" | sort)
  [[ -n $declared && $declared == "$expected" ]] || { echo "Missing audit in $src" >&2; exit 1; }
  echo "[$m]"
  out=$(lean -DwarningAsError=true -j2 -o "$m.olean" "$src") || { echo "$out" >&2; exit 1; }
  echo "$out"
  if grep -Ev "^'RainbowWindow\\.[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" <<< "$out"; then exit 1; fi
  checked=$(cut -d"'" -f2 <<< "$out" | sed 's/^RainbowWindow\.//' | sort)
  [[ $checked == "$expected" ]] || { echo "Unexpected audit in $src" >&2; exit 1; }
  count=$((count + $(wc -l <<< "$checked")))
done
echo "PASS ${#modules[@]} modules, $count audited theorems."
