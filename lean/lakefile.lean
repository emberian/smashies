-- SPDX-License-Identifier: AGPL-3.0-only
import Lake
open Lake DSL

package smashies where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require PositiveConeGram from git
  "https://github.com/emberian/spliff.git" @ "e86440e7a2f39af1ff92fcd15daa7b6b587eff46" / "lean"

@[default_target]
lean_lib Smashies where
  globs := #[.submodules `Smashies, .one `Smashies]

@[default_target]
lean_exe «smashies-emit» where
  root := `Smashies.Emit

@[default_target]
lean_exe «smashies-cli» where
  root := `Smashies.Cli

@[default_target]
lean_exe «smashies-audit» where
  root := `Smashies.Audit

@[default_target]
lean_exe «smashies-web-params» where
  root := `Smashies.WebParams
