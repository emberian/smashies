#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/../../lean"
lean --version
# Lake materializes the committed git revision on clean CI runners and
# reuses the checkout offline. A mismatched local tree is a build failure.
revision=$(python3 - <<'PYTHON'
import json, re
from pathlib import Path
lock = json.loads(Path("lake-manifest.json").read_text())
dep, = [p for p in lock["packages"] if p["name"] == "PositiveConeGram"]
rev = dep["rev"]
if (dep["type"] != "git" or dep["subDir"] != "lean" or
    dep["inputRev"] != rev or not re.fullmatch("[a-f0-9]{40}", rev) or
    f'"{dep["url"]}" @ "{rev}"' not in Path("lakefile.lean").read_text()):
    raise SystemExit("PositiveConeGram needs a matching pinned git revision")
print(rev)
PYTHON
)
lake build
test "$(git -C .lake/packages/PositiveConeGram rev-parse HEAD)" = "$revision"
./.lake/build/bin/smashies-audit
./.lake/build/bin/smashc self-test
./.lake/build/bin/smashies-web-params | diff -u ../web/src/constants.js -
./.lake/build/bin/smashies-web-params --swift | diff -u ../ios/Sources/SmashiesMetal/SpliffConstants.swift -
./.lake/build/bin/smashies-action-specs | diff -u ../web/src/action-specs.js -
./.lake/build/bin/smashies-action-specs --swift | diff -u ../ios/Sources/SmashiesMetal/ActionSpecs.swift -
./.lake/build/bin/smashies-cli self-test
lake exe smashies-emit
./.lake/build/bin/smashies-cli verify-elf ../target/deploy/smashies.so
