import Lake
open Lake DSL

require Kraken from git
  "https://github.com/AeneasVerif/kraken" @ "0ed346cb96b11324208bfecc55392edd8e5a25c7"

package «leanS3Kraken» where

@[default_target]
lean_lib «LeanS3Kraken» where
  roots := #[`LeanS3Kraken]
