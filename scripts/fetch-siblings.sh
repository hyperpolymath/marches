#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Fetch the sibling proof repositories marches cites, each at a pinned
# commit, into _build/dependencies (pattern: choreographic-types,
# residual-evidence-types). The siblings are read, never re-declared. One is
# also imported: tropical-types is a lake `require` in lakefile.toml at the
# SAME commit as TROPICAL_TYPES_COMMIT below (rung 3d), and
# .github/workflows/track-siblings.yml moves both pins together. Re-pin
# deliberately, one commit per pin, and update docs/kcut-correspondence.adoc
# to match.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

CHOREOGRAPHIC_TYPES_COMMIT="${CHOREOGRAPHIC_TYPES_COMMIT:-0593563a37a67ccf6d9b98384eb9a9422356e939}"
RESOURCE_ALGEBRA_COMMIT="${RESOURCE_ALGEBRA_COMMIT:-d02ec2402aac76d9aad73bdcfc57e7ed2ee38cc2}"
TROPICAL_TYPES_COMMIT="${TROPICAL_TYPES_COMMIT:-61db33728e6ee00d73f1bf859643cd2b95905f75}"
ECHO_TYPES_COMMIT="${ECHO_TYPES_COMMIT:-140002f1079a2527301735a3621b169b75df4622}"

# Fetch a sibling repository and check out its pinned commit.
# Arguments: $1 is the repository name under hyperpolymath; $2 is the commit.
# Clone into _build/dependencies/$1 if absent, refresh origin, then check out
# the commit and print the repository name and short HEAD. Git failures cause
# the script to exit via set -e.
fetch() {
  local name="$1" commit="$2" dir="_build/dependencies/$1"
  if [ ! -d "$dir" ]; then
    git clone --quiet "https://github.com/hyperpolymath/$name.git" "$dir"
  fi
  git -C "$dir" fetch --quiet origin
  git -C "$dir" checkout --quiet "$commit"
  echo "$name at $(git -C "$dir" rev-parse --short HEAD)"
}

mkdir -p _build/dependencies
fetch choreographic-types "$CHOREOGRAPHIC_TYPES_COMMIT"
fetch resource-algebra "$RESOURCE_ALGEBRA_COMMIT"
fetch tropical-types "$TROPICAL_TYPES_COMMIT"
fetch echo-types "$ECHO_TYPES_COMMIT"
