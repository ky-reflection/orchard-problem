import Orchard.ClipLocal

/-!
# Truncated reciprocal lengths for real cubic strips

One allowance applies to all the crossings of the original strip.
The curve and its group law are shared by the two directional gap
computations. No choice of a global origin is required as input.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p : Point}
  {κ : G} {g : Point → G} {d : Run} {F : Form ℝ}

theorem Labelled.sum_clipped (h : Labelled S W κ g p d) (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x))
    (T B A : ℕ) (ha : W.card ≤ A) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipAllowance A d.m T B := by
  have hp (x : Point) (hx : x ∈ d.partners) : f x ≤ (A-3)/2 := by
    by_cases hn : f x = 0
    · omega
    obtain ⟨_,e,j,hj,hw,hc⟩ := he x hx hn
    have hh : Labelled S W κ g x e := ⟨hj.valid,h.model,hw⟩
    have := hh.region_size
    omega
  apply le_min
  · have hh := sum_le_sum (s := d.partners) (f := fun x => clipValue T B (f x))
      (g := fun _ => clipValue T B ((A-3)/2)) (by
        intro x hx
        have := hp x hx
        unfold clipValue
        omega)
    rwa [sum_const,h.valid.card,smul_eq_mul] at hh
  · by_cases hu : d.m ≤ A-2*d.m
    · rw [ite_eq_left hu]
      have hh := sum_le_sum (s := d.partners) (f := fun x => clipValue T B (f x))
        (g := fun _ => T-B) (by intro x hx; unfold clipValue; omega)
      rwa [sum_const,h.valid.card,smul_eq_mul] at hh
    rw [ite_eq_right hu]
    exact h.sum_local hs f he T B _ (by have := h.unused_card; omega) (by omega)

theorem Run.Valid.sum_clipped (h : d.Valid S p) (hs : Spans S)
    (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, CrossScore S p x d (f x))
    (T B A : ℕ) (ha : (smoothSet S F).card ≤ A) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipAllowance A d.m T B := by
  let C : Curve := ⟨F,hf.1,hl⟩
  have hi : d.region p ⊆ smoothSet S F := h.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup o (medial C)
  have hm : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨h,group_model o (medial C) S,hi⟩
  exact hm.sum_clipped hs f (fun x hx => (he x hx).return_at hs hf hl) T B A ha

end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.sum_clipped
#print axioms Orchard.RealRows.Run.Valid.sum_clipped
