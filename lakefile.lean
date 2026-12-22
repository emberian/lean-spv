import Lake
open Lake DSL

package «lean-spv» where
  version := v!"0.1.0"
  moreLeancArgs := #["-O3", "-DNDEBUG"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, false⟩
  ]

@[default_target]
lean_lib «LeanSpv» where

lean_exe «leanspv-inspect» where
  root := `LeanSpv.Cli

lean_exe «leanspv-emit» where
  root := `LeanSpv.EmitMain
