import research.translation.GridOverlap
import research.translation.Phase7Recovery
import research.translation.Phase7PencilBridge
import research.translation.Phase7Semantics

/-! Downstream checks for the Phase 7 reduction and grid lemmas.
The consumer counts neighbours by the number of original points on their line. -/
noncomputable section
open scoped Classical
open Finset Orchard Orchard.RealRows.TheoremC

namespace CheckPhase7

def degree (S : Finset Point) (x : Point) :=
  (S.filter fun y => x ≠ y ∧ (pointsOn S (line x y)).card ≠ 3).card

theorem degree_eq {S : Finset Point} {x : Point} (hx : x ∈ S) :
    degree S x = defectDegree S x := by
  unfold degree defectDegree
  refine congrArg card ?_
  ext y
  rw [mem_filter,mem_defectNeighbors hx,mem_defectPairs]
  exact ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩

variable {S U : Finset Point} {a b c : Homogeneous} {K Δ : ℕ}

theorem direct_grid (sub : U ⊆ S) (nz : Homogeneous.det a b c ≠ 0)
    (box : ∀ p ∈ U, form c p ≠ 0 ∧ ∃ i j : ℕ, i < K ∧ j < K ∧
      form a p / form c p = (i:ℝ) ∧ form b p / form c p = (j:ℝ))
    (low : ∀ p ∈ U, degree S p ≤ Δ) :
    U.card^2 ≤ 4096*K^2*(Δ+1) ∧
    (U.card:ℝ) ≤ 48*K*(1+Real.sqrt Δ) := by
  have lat : Lattice U K U.card := by
    refine ⟨a,b,c,U,nz,Subset.refl U,le_rfl,?_⟩
    intro p hp
    obtain ⟨h,i,j,f,g,u,v⟩ := box p hp
    exact ⟨h,i,j,f,g,(div_eq_iff h).mp u,(div_eq_iff h).mp v⟩
  have l (p) (hp : p ∈ U) : defectDegree S p ≤ Δ := by
    rw [← degree_eq (sub hp)]
    exact low p hp
  exact ⟨(lat.low_defect sub l).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),lat.sqrt_bound sub l⟩

#print axioms direct_grid
#print axioms degree_eq
#print axioms eventual_reduction
#print axioms Grid.primitive_count
#print axioms Grid.primitive_unique
#print axioms Grid.direction_charge
#print axioms Grid.grid_arithmetic
#print axioms grid_collinear
#print axioms grid_parallel
#print axioms grid_few
#print axioms chart_defect_bound
#print axioms Lattice.degree_sum
#print axioms Lattice.total_defect
#print axioms Lattice.low_defect
#print axioms Lattice.sqrt_bound
#print axioms APcover.defect_overlap
#print axioms Pencil.product_overlap
#print axioms Pencil.with_join
#print axioms Pencil.active_overlap
#print axioms Pencil.active_neighbours
#print axioms Pencil.ap_active
#print axioms Pencil.ap_local
#print axioms Grid.no_excess
#print axioms Grid.second_moment_excess
#print axioms Grid.strong_member_excess
#check @Pencil.active_overlap
#check @Grid.strong_member_excess

-- Phase 7.1B downstream checks: good-point filtering, non-concurrent weighted triangles,
-- dominant pencil bridge to Vertical, and 23/15 endpoint conditional recovery.
#print axioms sum_defectDegree
#print axioms badSet_card_bound
#print axioms badPoint_pair_budget
#print axioms Grid.blockStarts_cover
#print axioms Grid.blockStarts_mult_le
#print axioms Grid.badIndices_card_le
#print axioms Grid.bad_window_count
#print axioms pruneTriple_linear
#print axioms pruneTriple_uncovered
#print axioms Pencil.goodActive_neighbours
#print axioms Pencil.goodActive_subset_reach
#print axioms Pencil.goodActive_sum_bound
#print axioms Pencil.ap_goodActive
#print axioms Pencil.goodActive_overlap
#print axioms Pencil.goodActive_sep
#print axioms Pencil.goodActive_overlap_real
#print axioms minimal_path_subcover
#print axioms goodClean_linear
#print axioms goodCoordinate
#print axioms goodMiss_bound
#print axioms goodClean_loss
#print axioms goodCoordinated_of_concurrent
#print axioms Grid.weighted_triangle_sq
#print axioms Grid.weighted_triangle_threshold
#print axioms Grid.bounded_mult_sq_sum
#print axioms Grid.pair_map_triangle_bound
#print axioms Grid.pair_map_triangle_bound_of_sq_sum
#print axioms Grid.join_line_global_cs
#print axioms Pencil.pairPool_sq_sum
#print axioms Pencil.Walk.marks_both
#print axioms Pencil.coordinated_dichotomy_at
#print axioms Pencil.active_join_sum_sq_le
#print axioms Pencil.nonconcurrent_mass_bound_at
#print axioms Pencil.concurrent_pruning_at
#print axioms Grid.strong_member_rest
#print axioms Pencil.dominant_pencil_extract
#print axioms Pencil.dominant_pencil_contradiction
#print axioms Grid.overlap_zero_excess
#print axioms Grid.phase7_finite_budget
#print axioms Grid.phase7_endpoint_budget
#print axioms Grid.phase7_endpoint_actual
#print axioms phase7_goodCoordinated_obstruction
#print axioms phase7_goodClean_obstruction
#print axioms phase7_endpoint_pencil_closure
#print axioms phase7_endpoint_conditional_recovery

#check @Pencil.goodActive_overlap
#check @goodClean_loss
#check @Pencil.concurrent_pruning_at
#check @Pencil.dominant_pencil_contradiction
#check @phase7_endpoint_conditional_recovery

-- Phase 7.2A downstream checks: 9D evaluation vectors, parameterized finite sweep,
-- unconditional SmallConics, non-circular 23/15 endpoint budgets, and Theorem D0.
#print axioms evalVec_ne_zero
#print axioms zeroSet_eq_of_nine_linearIndependent
#print axioms common_zeros_le_nine
#print axioms curve_filter_zeroSet_le_nine
#print axioms exists_nine_evalVec_linearIndependent_starting_at
#print axioms block_bound_cubic
#print axioms block_bound_quad
#print axioms block_bound_nine
#print axioms block_bound_nine_two
#print axioms block_bound_nine_two_subset
#print axioms ParamSchedule.blocks_incidence
#print axioms exists_paramRanking
#print axioms exists_paramSweep
#print axioms sweep_incidence_mul
#print axioms sweep_incidence_balanced
#print axioms rich_supports_bound
#print axioms rich_supports_bound_two
#print axioms pair_mass_bound
#print axioms pair_mass_bound_two
#print axioms phase7_small_conics
#print axioms phase7_small_conics_unconditional
#print axioms phase7_small_conics_of_power
#print axioms pair_union_at
#print axioms support_large_card_le
#print axioms dyadic_pair_sum_bound
#print axioms richPairAt_mass_of_slice_bound
#print axioms Grid.phase7_endpoint_for_scale
#print axioms budget_mul_le_of_ratio
#print axioms rich_mass_le_of_tail
#print axioms theorem_D0_rich_pair
#print axioms theorem_D0_explicit
#print axioms theorem_D0
#print axioms theorem_D0_little_o_pow
#print axioms theorem_D0_little_o
#print axioms theorem_D0_fixed_alpha
#print axioms theorem_D0_exp_153
#print axioms theorem_D0_canonical_unique
#print axioms theorem_D0_unique_nearest
#print axioms theorem_D0_two_sided_edit
#print axioms theorem_D0_raw_real_explicit
#print axioms theorem_D0_raw_real
#print axioms theorem_D0_raw_little_o
#print axioms theorem_D0_raw_fixed_alpha

#check @block_bound_nine_two_subset
#check @pair_mass_bound_two
#check @theorem_D0
#check @theorem_D0_little_o
#check @theorem_D0_fixed_alpha
#check @theorem_D0_canonical_unique
#check @theorem_D0_two_sided_edit
#check @theorem_D0_raw_real
end CheckPhase7
