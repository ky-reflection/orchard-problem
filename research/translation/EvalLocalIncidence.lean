import research.translation.EvalNine
import research.translation.EvalQuad
import research.translation.CIncidence

/-!
# Unified 9-Dimensional Local Block Incidence Bound for `Support S`

Splits any finite family `F` of supports (`∀ X ∈ F, Support S X`) into disjoint
cubic (`F_cubic`) and line-free quadratic (`F \ F_cubic`) subfamilies, combining
`block_bound_cubic` (`9 * |F_cubic| + |B|^9`) and `block_bound_quad`
(`4 * |F_quad| + |B|^5`) to obtain:
- `block_bound_nine`: `∑ X ∈ F, (X ∩ B).card ≤ 9 * F.card + B.card ^ 9 + B.card ^ 5`
- `block_bound_nine_two`: `∑ X ∈ F, (X ∩ B).card ≤ 9 * F.card + 2 * B.card ^ 9`
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Combined local block incidence bound for any family of cubic/quadratic supports. -/
theorem block_bound_nine {S : Finset Point} {F : Finset (Finset Point)}
    (hf : ∀ X ∈ F, Support S X) (B : Finset Point) :
    ∑ X ∈ F, (X ∩ B).card ≤ 9 * F.card + B.card ^ 9 + B.card ^ 5 := by
  let F_cubic := F.filter fun X => ∃ C : ProjectiveCubic.Curve, X = zeroSet S C.F
  let F_quad := F \ F_cubic
  have hsub : F_cubic ⊆ F := filter_subset _ _
  have hcubic : ∑ X ∈ F_cubic, (X ∩ B).card ≤ 9 * F_cubic.card + B.card ^ 9 :=
    block_bound_cubic (fun X hX => (mem_filter.mp hX).2) B
  have hquad : ∑ X ∈ F_quad, (X ∩ B).card ≤ 4 * F_quad.card + B.card ^ 5 :=
    block_bound_quad (S := S) (fun X hX => by
      obtain ⟨hXF, hnC⟩ := mem_sdiff.mp hX
      rcases hf X hXF with hC | hQ
      · exact (hnC (mem_filter.mpr ⟨hXF, hC⟩)).elim
      · exact hQ) B
  have hsum : ∑ X ∈ F_quad, (X ∩ B).card + ∑ X ∈ F_cubic, (X ∩ B).card =
      ∑ X ∈ F, (X ∩ B).card := sum_sdiff hsub
  have hcard : F_quad.card + F_cubic.card = F.card := card_sdiff_add_card_eq_card hsub
  omega

/-- Local block incidence bound matching `SweepRichSupports.rich_supports_bound_two`
at `C_loc = 2`. -/
theorem block_bound_nine_two {S : Finset Point} {F : Finset (Finset Point)}
    (hf : ∀ X ∈ F, Support S X) (B : Finset Point) :
    ∑ X ∈ F, (X ∩ B).card ≤ 9 * F.card + 2 * B.card ^ 9 := by
  have h9 := block_bound_nine hf B
  have hpow : B.card ^ 5 ≤ B.card ^ 9 := by
    by_cases h0 : B.card = 0
    · simp [h0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide)
  omega

/-- Subset-quantified adapter matching `ParamBlocks.incidence` / `ParamSchedule.blocks_incidence`
with `C_loc = 2`. -/
theorem block_bound_nine_two_subset {S : Finset Point} {F : Finset (Finset Point)}
    (hf : ∀ X ∈ F, Support S X) :
    ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + 2 * B.card ^ 9 :=
  fun _ hV B => block_bound_nine_two (fun X hX => hf X (hV hX)) B

#print axioms block_bound_nine
#print axioms block_bound_nine_two
#print axioms block_bound_nine_two_subset

end Orchard.RealRows.TheoremC
