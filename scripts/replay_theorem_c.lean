import Lean.Replay
import Lean.CoreM

/-!
Kernel replay for all public roots. Read local module data without
importing the project into the base kernel environment. Replay over the
union of external imports. The checker is the toolchain's Lean kernel.
Run after building the semantic audit, with
  lake env lean --run scripts/replay_theorem_c.lean
-/
open Lean

def localModule (n : Name) : Bool :=
  [`Orchard, `OrchardExtensions, `research, `triples].any (·.isPrefixOf n)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := [`research.phase86.Projective, `research.phase86.Coset, `research.phase86.GPSwitch,
    `Orchard, `OrchardExtensions, `research.translation,
    `research.translation.MultiplicityCollision, `research.translation.CriticalScale,
    `research.translation.ArcResults]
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
  for n in [`OrchardAudit86.stability,
            `OrchardAudit86.subquadratic,
            `OrchardAudit86.canonical,
            `OrchardAudit86.raw_subquadratic,
            `OrchardAudit86.projective_stability,
            `OrchardAudit86.projective_subquadratic,
            `Orchard.RealRows.TheoremC.pencil_goal, `Orchard.RealRows.TheoremC.theorem_C,
            `Orchard.RealRows.TheoremC.direct_C, `Orchard.RealRows.TheoremC.real_C,
            `Orchard.RealRows.TheoremC.theorem_C_plus, `Orchard.RealRows.TheoremC.real_C_plus,
            `Orchard.RealRows.TheoremC.real_edit_bound, `Orchard.RealRows.TheoremC.canonical_distance,
            `Orchard.RealRows.TheoremC.sharp_canonical, `Orchard.RealRows.TheoremC.third_radius,
            `Orchard.RealRows.TheoremC.Nested.sharp_examples,
            `Orchard.RealRows.TheoremC.Spectrum.retained_identity,
            `Orchard.RealRows.TheoremC.Spectrum.quantization_iff,
            `Orchard.RealRows.TheoremC.Spectrum.quantization_of_cap,
            `Orchard.RealRows.TheoremC.Spectrum.incidence_loss,
            `Orchard.RealRows.TheoremC.Spectrum.incidence_cube,
            `Orchard.RealRows.TheoremC.Spectrum.incidence_iff,
            `Orchard.RealRows.TheoremC.Spectrum.quantization_criteria,
            `Orchard.RealRows.TheoremC.Spectrum.cube_quantization,
            `Orchard.RealRows.TheoremC.Spectrum.Shift.ideal_bound,
            `Orchard.RealRows.TheoremC.Spectrum.many_grid_barrier,
            `Orchard.ProjectiveCubic.PencilAxes.algebraic_marks,
            `Orchard.RealRows.TheoremC.Spectrum.Elim.eliminate,
            `Orchard.RealRows.TheoremC.Spectrum.primitive_descent,
            `Orchard.RealRows.TheoremC.Spectrum.Primitive.smooth_obstruction,
            `Orchard.RealRows.TheoremC.Spectrum.Primitive.node_obstruction,
            `Orchard.ProjectiveCubic.PencilAxes.projection_rigidity,
            `Orchard.RealRows.TheoremC.Spectrum.Mesh.short_cubic,
            `Orchard.ProjectiveCubic.PencilAxes.Joined.grid,
            `Orchard.ZeroCount.Family.characteristic,
            `Orchard.ZeroCount.Family.Rat.split,
            `Orchard.ZeroCount.Family.Good.adjoin,
            `Orchard.ZeroCount.Patch.marked_bound,
            `Orchard.ZeroCount.budget,
            `Orchard.ZeroCount.Edge.tenth,
            `Orchard.ZeroCount.scale_cover,
            `Orchard.ZeroCount.Patch.count,
            `Orchard.ZeroCount.grid_power,
            `Orchard.RealRows.TheoremC.Spectrum.ray_power,
            `Orchard.RealRows.TheoremC.Spectrum.ray_saving,
            `Orchard.RealRows.TheoremC.Spectrum.incidence_saving,
            `Orchard.RealRows.TheoremC.Spectrum.linear_power_bound,
            `Orchard.RealRows.TheoremC.Spectrum.critical_incidence,
            `Orchard.RealRows.TheoremC.Spectrum.canonical_cap,
            `Orchard.RealRows.TheoremC.Spectrum.subcritical,
            `Orchard.RealRows.TheoremC.Spectrum.weighted,
            `Orchard.RealRows.TheoremC.Spectrum.scalar,
            `Orchard.RealRows.TheoremC.Spectrum.sparse_sum,
            `Orchard.RealRows.TheoremC.Spectrum.uniform_tail,
            `Orchard.RealRows.TheoremC.Spectrum.Band.two_marks,
            `Orchard.RealRows.TheoremC.Spectrum.Band.layers,
            `Orchard.RealRows.TheoremC.Spectrum.Band.outer,
            `Orchard.RealRows.TheoremC.Spectrum.Band.inner,
            `Orchard.RealRows.TheoremC.Spectrum.Band.crossing,
            `Orchard.RealRows.TheoremC.Spectrum.Band.Regime.products,
            `Orchard.RealRows.TheoremC.Spectrum.Band.critical_band,
            `Orchard.RealRows.TheoremC.Spectrum.Band.model_band,
            `Orchard.RealRows.TheoremC.Spectrum.Band.track,
            `Orchard.RealRows.TheoremC.Spectrum.Band.weight_limit,
            `Orchard.RealRows.TheoremC.Spectrum.Band.bounds,
            `Orchard.RealRows.TheoremC.Spectrum.Band.attained,
            `Orchard.RealRows.TheoremC.Spectrum.Band.offset_spectrum,
            `Orchard.RealRows.TheoremC.Spectrum.Band.adjacent_iff,
            `Orchard.RealRows.TheoremC.Spectrum.Band.reads_iff,
            `Orchard.RealRows.TheoremC.Spectrum.Band.ordinary_readout,
            `Orchard.RealRows.TheoremC.Spectrum.Band.centered_readout,
            `Orchard.RealRows.TheoremC.Spectrum.Band.continuous_readout,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.subgroup,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.pattern,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.successes,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.tangent_odd,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.punctured_counts,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.transport,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.realize,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.first,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.second,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.exact_pair,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.half,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.collisions,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.arbitrarily_large,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.always_wrong,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.no_decoder,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.fresh,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.extend,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.padded,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.weight_to_observation,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.extra_scale,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.all_scales,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.fail_above,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.below,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.decoder_threshold,
            `Orchard.upper_from_875,
            `Orchard.maximum_from_875,
            `Orchard.least_le_875,
            `Orchard.Nineteen.threshold_lower,
            `Orchard.RealRows.Rigidity.classification,
            `Orchard.RealRows.Rigidity.complete_coset,
            `Orchard.RealRows.Second.complete_spectrum,
            `Orchard.RealRows.Second.second_upper,
            `Orchard.RealRows.Second.noncomplete_maximum,
            `Orchard.RealRows.Second.above_second,
            `Orchard.RealRows.Second.defect_spectrum,
            `Orchard.RealRows.Second.unique_hole,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.fresh_preserving,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.extend_preserving,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.pure_simple,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.padded_simple,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.all_scales_simple,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.at_most_three,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.no_large,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.ordinary_count,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.same_profile,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.profile_pairs,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.profile_failure,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.profile_threshold,
            `Orchard.RealRows.TheoremC.Spectrum.Collision.example_342,
            `Orchard.RealRows.TheoremC.half_separation,
            `Orchard.RealRows.TheoremC.NearParent.half,
            `Orchard.RealRows.TheoremC.real_exponent,
            `Orchard.RealRows.TheoremC.real_ceiling,
            `Orchard.RealRows.TheoremC.raw_defect,
            `Orchard.RealRows.TheoremC.exact_lines,
            `Orchard.RealRows.TheoremC.Spectrum.edit_identity,
            `Orchard.RealRows.TheoremC.Spectrum.pure_identity,
            `Orchard.RealRows.TheoremC.Spectrum.scalar_iff_weighted,
            `Orchard.RealRows.TheoremC.Spectrum.weighted_iff_sparse,
            `Orchard.RealRows.TheoremC.Spectrum.sparse_iff_tail,
            `Orchard.RealRows.TheoremC.Spectrum.critical] do
    let some (.thmInfo _) := kernel.find? n | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Replayed {n}"
