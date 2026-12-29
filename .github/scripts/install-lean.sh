#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
test "$(cat lean/lean-toolchain)" = 'leanprover/lean4:v4.37.1'
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) host=linux ;;
  Linux-aarch64) host=linux_aarch64 ;;
  Darwin-arm64) host=darwin_aarch64 ;;
  *) echo "Unsupported native runner" >&2; exit 1 ;;
esac
archive="lean-4.37.1-$host.tar.zst"
cd "$RUNNER_TEMP"
gh release download v4.37.1 --repo leanprover/lean4 --pattern "$archive"
digest=$(gh api repos/leanprover/lean4/releases/tags/v4.37.1 \
  --jq ".assets[] | select(.name == \"$archive\") | .digest")
test "$digest" = "sha256:$(shasum -a 256 "$archive" | cut -d ' ' -f1)"
mkdir lean
zstd -dc "$archive" | tar -xf - -C lean --strip-components=1
echo "$RUNNER_TEMP/lean/bin" >> "$GITHUB_PATH"
