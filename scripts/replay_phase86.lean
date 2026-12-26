import Lean.Replay
import Lean.CoreM

/- Variant of scripts/replay_phase7.lean for the complete Phase 8.6
import closure. Replay all local constants over Lean and mathlib. -/
open Lean

def localModule (n : Name) : Bool :=
  [`Orchard, `OrchardExtensions, `research, `triples].any (·.isPrefixOf n)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := [`research.phase86.Projective]
  let mut visited : NameSet := {}
  let mut deps : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  let mut skipped := 0
  repeat
    let name :: rest := pending | break
    pending := rest
    if visited.contains name then continue
    visited := visited.insert name
    if !localModule name then
      deps := deps.insert name
      continue
    let path ← findOLean name
    let mut parts := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let next := level.adjustFileName path
      if ← next.pathExists then parts := parts.push next
    let data ← readModuleDataParts parts
    let some (m, _) := data.back? | throw (IO.userError s!"Missing data for {name}")
    files := files + 1
    for i in m.imports do pending := i.module :: pending
    for ci in m.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Excluded from replay: {name} / {ci.name}"
        skipped := skipped + 1
        continue
      if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
      constants := constants.insert ci.name ci
  IO.println s!"Read {files} local modules and selected {constants.size} constants ({skipped} unsafe or partial excluded)."
  (← IO.getStdout).flush
  let imports := deps.toList.toArray.map fun n => ({module := n} : Import)
  let base ← importModules imports {}
  let mut kernel := base.toKernelEnv
  for n in constants.keys do
    if kernel.find? n |>.isSome then throw (IO.userError s!"Duplicate base declaration {n}")
  kernel ← kernel.replay constants
  for n in [`OrchardAudit86.Anchor.ap_actual,
            `OrchardAudit86.Weave.gp_bound,
            `OrchardAudit86.GP.Arc.actual_cost,
            `OrchardAudit86.Weave.ordered,
            `OrchardAudit86.stability,
            `OrchardAudit86.subquadratic,
            `OrchardAudit86.canonical,
            `OrchardAudit86.raw_subquadratic,
            `OrchardAudit86.Chart.Pull.star_map,
            `OrchardAudit86.projective_stability,
            `OrchardAudit86.projective_subquadratic] do
    let some (.thmInfo _) := kernel.find? n | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Replayed {n}"
