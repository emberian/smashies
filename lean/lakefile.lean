-- SPDX-License-Identifier: AGPL-3.0-only
import Lake
open Lake DSL

package smashies where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require PositiveConeGram from git
  "https://github.com/emberian/spliff.git" @ "f8e349ce2dee9bbc9ae81ffdd495374e39a78660" / "lean"

@[default_target]
lean_lib Smashies where
  globs := #[.submodules `Smashies, .one `Smashies]

@[default_target]
lean_exe «smashies-emit» where
  root := `Smashies.Tools.Emit

@[default_target]
lean_exe «smashies-cli» where
  root := `Smashies.Tools.Cli

@[default_target]
lean_exe «smashies-audit» where
  root := `Smashies.Tools.Audit

@[default_target]
lean_exe «smashies-web-params» where
  root := `Smashies.Tools.WebParams

@[default_target]
lean_exe «smashies-action-specs» where
  root := `Smashies.Tools.ActionSpecs

@[default_target]
lean_exe «smashc» where
  root := `Smashies.Tools.Smashc
