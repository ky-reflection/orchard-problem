import Lean.Replay
import Lean.CoreM

/-!
Focused kernel replay for Phase 7 (7.0 + 7.1A + 7.1B + 7.2A Theorem D₀).
Reads local `.olean` data without importing the project into the base kernel
environment, checks that no local axioms exist, replays all local constants in
the transitive closure of `research.translation.Phase7Semantics` over the union
of external imports, and confirms all key Theorem D₀ declarations exist in the
replayed kernel environment.
Run after `lake build OrchardSpectrum`:
  lake env lean --run scripts/replay_phase7.lean
-/
open Lean

def localModule (n : Name) : Bool :=
  [`Orchard, `OrchardExtensions, `research, `triples].any (·.isPrefixOf n)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := [`research.translation.Phase7Semantics]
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
  for n in [`Orchard.RealRows.TheoremC.block_bound_nine_two_subset,
            `Orchard.RealRows.TheoremC.rich_supports_bound_two,
            `Orchard.RealRows.TheoremC.pair_mass_bound_two,
            `Orchard.RealRows.TheoremC.phase7_small_conics_unconditional,
            `Orchard.RealRows.TheoremC.Pencil.goodActive_overlap,
            `Orchard.RealRows.TheoremC.goodClean_loss,
            `Orchard.RealRows.TheoremC.Pencil.concurrent_pruning_at,
            `Orchard.RealRows.TheoremC.Pencil.dominant_pencil_contradiction,
            `Orchard.RealRows.TheoremC.theorem_D0_explicit,
            `Orchard.RealRows.TheoremC.theorem_D0,
            `Orchard.RealRows.TheoremC.theorem_D0_little_o,
            `Orchard.RealRows.TheoremC.theorem_D0_fixed_alpha,
            `Orchard.RealRows.TheoremC.theorem_D0_exp_153,
            `Orchard.RealRows.TheoremC.theorem_D0_canonical_unique,
            `Orchard.RealRows.TheoremC.theorem_D0_unique_nearest,
            `Orchard.RealRows.TheoremC.theorem_D0_two_sided_edit,
            `Orchard.RealRows.TheoremC.theorem_D0_raw_real,
            `Orchard.RealRows.TheoremC.theorem_D0_raw_little_o,
            `Orchard.RealRows.TheoremC.theorem_D0_raw_fixed_alpha] do
    let some (.thmInfo _) := kernel.find? n | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Replayed {n}"
