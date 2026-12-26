import research.phase86.Projective
import research.phase86.Coset
import research.phase86.GPSwitch
import Lean

/- Include both supplementary modules in the sweep. Report the compiler's
theorem count separately from the number of named release statements. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut thms := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants do
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      if !(`research.phase86).isPrefixOf mod then continue
      modules := modules.insert mod
      if info.isAxiom then throwError "local axiom {name}"
      if info.isUnsafe || info.isPartial then continue
      let axs ← collectAxioms name
      for ax in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      total := total+1
      if let .thmInfo _ := info then thms := thms + 1
  unless total > 0 && thms > 0 do throwError "No stability declarations found"
  IO.println s!"PASS {modules.toList.length} Phase 8.6 modules, {total} safe declarations, {thms} kernel theorems"
