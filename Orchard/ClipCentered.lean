import Orchard.ClipTrim

/-!
# Scores on a centred interval of a real cubic strip

One allowance applies to all the crossings of the original strip.
The curve and its group law are shared by the two directional gap
computations. No choice of a global origin is required as input.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Clip
open Orchard.Dual (Spans)
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p : Point}
  {κ : G} {g : Point → G} {d : Run} {F : Form ℝ}

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem sum_trim_local (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x))
    (T B u t : ℕ) (ha : (d.unused W g).card ≤ u) (hu : u < d.m) :
    ∑ i ∈ Ico t (d.m-t),
      (clipValue T B (f (d.q i)) + clipValue T B (f (d.r i))) ≤ clipTrimLocal d.m u t T B := by
  have hc := ha.trans_lt hu
  obtain ⟨k,_,hk⟩ := h.gap_exists hc
  have hflip : (d.flip.unused W g).card < d.flip.m := by rwa [Run.flip_unused]
  obtain ⟨l,_,hl⟩ := h.flip.gap_exists hflip
  have hkl := h.gap_sum hc hk hl
  obtain ⟨x,hx⟩ := h.entry hk
  obtain ⟨y,hy⟩ := h.flip.entry hl
  apply le_trans _ (sum_trimmed x y d.m u t T B)
  apply sum_le_sum
  intro i hi
  have hi : i < d.m := by have := mem_Ico.mp hi; omega
  exact h.clipped_pair (h.return_width hs hi (he _ (Run.q_mem hi)))
    (h.return_width_right hs hi (he _ (Run.r_mem hi))) hx hy hk hl (by omega) hu (by omega) T B

theorem sum_clipped_centered (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x))
    (T B A : ℕ) (ha : W.card ≤ A) (t : ℕ) :
    ∑ i ∈ Ico t (d.m-t),
      (clipValue T B (f (d.q i)) + clipValue T B (f (d.r i))) ≤ clipTrim A d.m t T B := by
  have hp (x : Point) (hx : x ∈ d.partners) : f x ≤ (A-3)/2 := by
    by_cases hn : f x = 0
    · omega
    obtain ⟨_,e,j,hj,hw,hc⟩ := he x hx hn
    have hh : Labelled S W κ g x e := ⟨hj.valid,h.model,hw⟩
    have := hh.region_size
    omega
  apply le_min
  · apply Clip.constant
    intro i hi
    have := hp _ (Run.q_mem hi)
    have := hp _ (Run.r_mem hi)
    unfold clipValue
    omega
  by_cases hu : d.m ≤ A-2*d.m
  · rw [ite_eq_left hu]
    apply Clip.constant
    intro i hi
    unfold clipValue
    omega
  rw [ite_eq_right hu]
  exact h.sum_trim_local hs f he T B _ t (by have := h.unused_card; omega) (by omega)

end Labelled

theorem Run.Valid.sum_clipped_centered (h : d.Valid S p) (hs : Spans S)
    (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, CrossScore S p x d (f x))
    (T B A : ℕ) (ha : (smoothSet S F).card ≤ A) (t : ℕ) :
    ∑ i ∈ Ico t (d.m-t),
      (clipValue T B (f (d.q i)) + clipValue T B (f (d.r i))) ≤ clipTrim A d.m t T B := by
  let C : Curve := ⟨F,hf.1,hl⟩
  have hi : d.region p ⊆ smoothSet S F := h.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup o (medial C)
  have hm : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨h,group_model o (medial C) S,hi⟩
  exact hm.sum_clipped_centered hs f (fun x hx => (he x hx).return_at hs hf hl) T B A ha t

end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.sum_trim_local
#print axioms Orchard.RealRows.Run.Valid.sum_clipped_centered
