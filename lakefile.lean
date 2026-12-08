import Lake
open Lake DSL

package «laguerre» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «LaguerreSonineBarriers» where
  srcDir := "lean"

@[default_target]
lean_lib «LaguerreSonineCerts» where
  srcDir := "lean"
