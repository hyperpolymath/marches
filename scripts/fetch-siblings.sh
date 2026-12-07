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

CHOREOGRAPHIC_TYPES_COMMIT="${CHOREOGRAPHIC_TYPES_COMMIT:-d570940fc2ba5bcfc0e49cbae99a9492524d5ebb}"
RESOURCE_ALGEBRA_COMMIT="${RESOURCE_ALGEBRA_COMMIT:-299d3dbea5104c1ed0d8f8ac063724e1ba6fa60b}"
TROPICAL_TYPES_COMMIT="${TROPICAL_TYPES_COMMIT:-eec4181133f0346cfb92b8e547d189ad8f82d9e8}"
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
