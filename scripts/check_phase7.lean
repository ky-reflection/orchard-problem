import research.translation.GridOverlap
import research.translation.Phase7Recovery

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
end CheckPhase7
