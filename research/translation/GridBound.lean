import research.translation.PrimitiveDirections
import research.translation.GridHeavy
import research.translation.GridProjective

/-! Defects are measured in the original affine set, even when the lattice
witness uses a different chart and contains only a subset of the originals. -/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC
open Orchard.Grid
variable {S U : Finset Point} {K M Δ : ℕ}

/-- One integral grid in a fixed chart. The ambient set S need not lie in the chart. -/
theorem chart_defect_bound (sub : U ⊆ S) (g : Rechart) (X Y : Point → ℕ)
    (good : ∀ p ∈ U, g.good p)
    (coord : ∀ p ∈ U, g.image p = ((X p:ℝ),(Y p:ℝ)))
    (hx : ∀ p ∈ U, X p < K) (hy : ∀ p ∈ U, Y p < K) :
    U.card^3 ≤ 1536*K^2*(U.card + ∑ x ∈ U, defectDegree S x) := by
  rcases U.eq_empty_or_nonempty with e|⟨p,hp⟩
  · simp [e]
  apply grid_arithmetic (Nat.zero_lt_of_lt (hx p hp))
  intro R large
  have h := direction_charge U (primitiveDirs R) (gridLabel X Y) (defectNeighbors S)
    (2*K*R+1) (by
      intro v hv
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hv).1
      exact grid_few hx hy (mem_Icc.mp a).2 (mem_Icc.mp b).2)
    (by
      intro x h y k ne v hv w hw e f
      have a := (mem_Icc.mp (mem_product.mp (mem_filter.mp hv).1).1).1
      exact primitive_unique hv hw (grid_parallel good coord a h k ne e f))
    (by
      intro v hv x h count y k ne e
      have a := (mem_Icc.mp (mem_product.mp (mem_filter.mp hv).1).1).1
      refine (mem_defectNeighbors (sub h)).mpr (mem_defectPairs.mpr ⟨sub h,sub k,ne,?_⟩)
      have many : 4 ≤ (pointsOn S (line x y)).card := by
        refine count.trans (card_le_card ?_)
        intro z hz
        obtain ⟨u,f⟩ := mem_filter.mp hz
        exact mem_pointsOn.mpr ⟨sub u,grid_collinear good coord a h k u e f⟩
      exact ne_of_gt many) large
  have h' := Nat.mul_le_mul_left (3*U.card) (primitive_count R)
  rw [mul_left_comm _ 4] at h'
  exact h'.trans (by unfold defectDegree; omega)

/-- Select exactly M originals from a lattice witness, so the additive M in the
total degree estimate is unaffected by surplus points. -/
theorem Lattice.degree_sum (lat : Lattice U K M) (sub : U ⊆ S) :
    ∃ V ⊆ U, V.card = M ∧ M^3 ≤ 1536*K^2*(M + ∑ x ∈ V, defectDegree S x) := by
  obtain ⟨a,b,c,T,nz,s,h,w⟩ := lat
  obtain ⟨V,i,e⟩ := exists_subset_card_eq h
  have sv := i.trans s
  let g : Rechart := ⟨a,b,c,nz⟩
  have good (p) (hp : p ∈ V) : g.good p := (w p (i hp)).1
  choose! X Y hx hy l r using fun p (hp : p ∈ V) => (w p (i hp)).2
  refine ⟨V,sv,e,?_⟩
  rw [← e]
  apply chart_defect_bound (sv.trans sub) g X Y good _ hx hy
  intro p hp
  exact Prod.ext ((div_eq_iff (good p hp)).mpr (l p hp))
    ((div_eq_iff (good p hp)).mpr (r p hp))

theorem Lattice.total_defect (lat : Lattice U K M) (sub : U ⊆ S) :
    M^3 ≤ 1536*K^2*(M + ∑ x ∈ U, defectDegree S x) := by
  obtain ⟨V,s,_,h⟩ := lat.degree_sum sub
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_le_sum_of_subset s) _))

theorem Lattice.low_defect (lat : Lattice U K M) (sub : U ⊆ S)
    (low : ∀ p ∈ U, defectDegree S p ≤ Δ) :
    M^2 ≤ 1536*K^2*(Δ+1) := by
  rcases Nat.eq_zero_or_pos M with e|pos
  · simp [e]
  obtain ⟨V,s,e,h⟩ := lat.degree_sum sub
  have u : (∑ x ∈ V, defectDegree S x) ≤ M*Δ := by
    rw [← e]
    exact sum_le_card_nsmul V _ _ fun x hx => low x (s hx)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = M^3 := by ring
    _ ≤ _ := h
    _ ≤ 1536*K^2*(M + M*Δ) := Nat.mul_le_mul_left _ (Nat.add_le_add_left u M)
    _ = _ := by ring

theorem Lattice.sqrt_bound (lat : Lattice U K M) (sub : U ⊆ S)
    (low : ∀ p ∈ U, defectDegree S p ≤ Δ) :
    (M : ℝ) ≤ 48*K*(1+Real.sqrt Δ) := by
  have h : (M:ℝ)^2 ≤ 1536*(K:ℝ)^2*((Δ:ℝ)+1) := by exact_mod_cast lat.low_defect sub low
  have u : (Δ:ℝ)+1 ≤ (1 + Real.sqrt Δ)^2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ Δ by positivity),Real.sqrt_nonneg (Δ:ℝ)]
  have b : (M:ℝ)^2 ≤ (48*K*(1+Real.sqrt Δ))^2 := by
    rw [mul_pow,mul_pow]
    exact h.trans (mul_le_mul (by gcongr; norm_num) u (by positivity) (by positivity))
  exact le_of_sq_le_sq b (by positivity)

#print axioms Lattice.sqrt_bound
#print axioms chart_defect_bound
#print axioms Lattice.degree_sum
#print axioms Lattice.total_defect
#print axioms Lattice.low_defect
end Orchard.RealRows.TheoremC
