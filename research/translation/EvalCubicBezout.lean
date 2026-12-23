import research.translation.EvalCubic
import Orchard.Polar
import Orchard.CubicStar

/-!
# Generalized Affine Bézout Bound for Real Cubics vs Any Non-Proportional Form

Proves that a full, line-free real cubic `F` shares at most `9` affine zeros with
ANY nonzero ternary cubic form `G` (`formCoeffs G ≠ 0`) that is not proportional
to `F` (`OrchardPlane.differentForms F G`), covering both:
- `G.full`: full degree-3 forms via `OrchardPlane.affine_nine`.
- `¬ G.full`: degree `≤ 2` forms (quadratic, linear, or nonzero constant) via
  `Orchard.RealRows.Quad.six` (`≤ 6 ≤ 9`).
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

open OrchardPlane (Form)

/-- Extract the degree `≤ 2` part of a ternary cubic form `G` as a `Quad`. -/
def lowerQuad (G : Form ℝ) : Quad :=
  ⟨G.c20, G.c11, G.c02, G.c10, G.c01, G.c00⟩

/-- If a cubic form `G` is not full (all degree-3 coefficients vanish), its
affine evaluation coincides everywhere with `lowerQuad G`. -/
theorem value_eq_lowerQuad_of_not_full {G : Form ℝ} (hnot : ¬ G.full) (x y : ℝ) :
    G.value x y = (lowerQuad G).value x y := by
  have h30 : G.c30 = 0 := by_contra fun hn => hnot (Or.inl hn)
  have h21 : G.c21 = 0 := by_contra fun hn => hnot (Or.inr (Or.inl hn))
  have h12 : G.c12 = 0 := by_contra fun hn => hnot (Or.inr (Or.inr (Or.inl hn)))
  have h03 : G.c03 = 0 := by_contra fun hn => hnot (Or.inr (Or.inr (Or.inr hn)))
  dsimp only [Form.value, Quad.value, lowerQuad]
  rw [h30, h21, h12, h03]
  ring1

/-- Generalized affine Bézout bound: a full, line-free real cubic `F` and any
nonzero cubic form `G` (of arbitrary affine degree `0, 1, 2, 3`) not proportional
to `F` have at most `9` common affine zeros in any finite set `A`. -/
theorem common_zeros_le_nine {F G : Form ℝ} (hf : F.full) (hl : F.noLine)
    (hG0 : formCoeffs G ≠ 0) (hdiff : OrchardPlane.differentForms F G)
    {A : Finset Point} (h : ∀ p ∈ A, F.value p.1 p.2 = 0 ∧ G.value p.1 p.2 = 0) :
    A.card ≤ 9 := by
  by_cases hGfull : G.full
  · have hc := OrchardPlane.affine_nine OrchardPlane.many_ordered hf hl hGfull hdiff
      A.toList A.nodup_toList (fun p hp => h p (mem_toList.mp hp))
    rwa [length_toList] at hc
  · have hQnz : ∃ x y : ℝ, (lowerQuad G).value x y ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := (exists_value_ne_zero_iff G).mpr hG0
      exact ⟨x, y, by rwa [← value_eq_lowerQuad_of_not_full hGfull x y]⟩
    have hle6 : A.card ≤ 6 :=
      Quad.six hf hl hQnz fun p hp =>
        ⟨(h p hp).1, by rw [← value_eq_lowerQuad_of_not_full hGfull p.1 p.2]; exact (h p hp).2⟩
    omega

/-- Filtered zero-set form of the generalized affine Bézout bound. -/
theorem filter_zeroSet_le_nine (S : Finset Point) {F G : Form ℝ}
    (hf : F.full) (hl : F.noLine)
    (hG0 : formCoeffs G ≠ 0) (hdiff : OrchardPlane.differentForms F G) :
    ((zeroSet S F).filter fun p => G.value p.1 p.2 = 0).card ≤ 9 := by
  apply common_zeros_le_nine hf hl hG0 hdiff
  intro p hp
  obtain ⟨hpZ, hpG⟩ := mem_filter.mp hp
  exact ⟨(mem_zeroSet.mp hpZ).2, hpG⟩

/-- Generalized Bézout intersection bound for any `C : ProjectiveCubic.Curve`
and any nonzero ternary cubic form `G` not proportional to `C.F`. -/
theorem curve_filter_zeroSet_le_nine (S : Finset Point) (C : ProjectiveCubic.Curve)
    {G : Form ℝ} (hG0 : formCoeffs G ≠ 0) (hdiff : OrchardPlane.differentForms C.F G) :
    ((zeroSet S C.F).filter fun p => G.value p.1 p.2 = 0).card ≤ 9 :=
  filter_zeroSet_le_nine S C.full C.noLine hG0 hdiff

#print axioms value_eq_lowerQuad_of_not_full
#print axioms common_zeros_le_nine
#print axioms filter_zeroSet_le_nine
#print axioms curve_filter_zeroSet_le_nine

end Orchard.RealRows.TheoremC
