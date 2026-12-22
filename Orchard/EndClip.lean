import Orchard.EndWidth
import Orchard.ClipWidth

/-!
# Truncated reciprocal lengths including both endpoints

The old charge is valid across the full partner set as soon as
both strings of the returning strip reach two columns past the
original pivot. The charging strip has no depth restriction.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open Clip
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p : Point}
  {κ : G} {g : Point → G} {d : Run} {F : Form ℝ}

theorem Labelled.sum_local_inside (h : Labelled S W κ g p d) (hs : Spans S)
    (ht : d.Traced S p) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnInside S W p x (f x))
    (T B u : ℕ) (ha : (d.unused W g).card ≤ u) (hu : u < d.m) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipLocal d.m u T B := by
  have hc := ha.trans_lt hu
  obtain ⟨k,_,hk⟩ := h.gap_exists hc
  have hflip : (d.flip.unused W g).card < d.flip.m := by rwa [Run.flip_unused]
  obtain ⟨l,_,hl⟩ := h.flip.gap_exists hflip
  have hkl := h.gap_sum hc hk hl
  obtain ⟨x,hx⟩ := h.entry hk
  obtain ⟨y,hy⟩ := h.flip.entry hl
  rw [h.valid.sum_partners (fun x => clipValue T B (f x))]
  apply le_trans _ (sum_account x y d.m u T B)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  exact h.clipped_pair (h.end_width hs ht hi (he _ (Run.q_mem hi)))
    (h.end_width_right hs ht hi (he _ (Run.r_mem hi))) hx hy hk hl (by omega) hu (by omega) T B

theorem Labelled.sum_clipped_inside (h : Labelled S W κ g p d) (hs : Spans S)
    (ht : d.Traced S p) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnInside S W p x (f x))
    (T B A : ℕ) (ha : W.card ≤ A) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipAllowance A d.m T B := by
  have hp (x : Point) (hx : x ∈ d.partners) : f x ≤ (A-3)/2 := by
    by_cases hn : f x = 0
    · omega
    obtain ⟨e,j,hj,hw,hc⟩ := he x hx hn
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
    exact h.sum_local_inside hs ht f he T B _ (by have := h.unused_card; omega) (by omega)

theorem Run.Valid.sum_clipped_inside (h : d.Valid S p) (hs : Spans S)
    (ht : d.Traced S p)
    (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, ReturnInside S (smoothSet S F) p x (f x))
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
  exact hm.sum_clipped_inside hs ht f he T B A ha

theorem Run.Valid.sum_clipped_deep (h : d.Valid S p) (hs : Spans S)
    (ht : d.Traced S p) (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, f x ≠ 0 →
      ∃ e j, Interior S x p e j ∧ 0 < j ∧ j+3 < e.m ∧ f x ≤ e.m)
    (T B A : ℕ) (ha : (smoothSet S F).card ≤ A) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipAllowance A d.m T B := by
  refine h.sum_clipped_inside hs ht hf hl f ?_ T B A ha
  intro x hx hn
  obtain ⟨e,j,hj,ha,hb,hc⟩ := he x hx hn
  exact ⟨e,j,hj,hj.deep_inside hs ha hb h ht hx hf hl,hc⟩

end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.sum_clipped_inside
#print axioms Orchard.RealRows.Run.Valid.sum_clipped_inside
#print axioms Orchard.RealRows.Run.Valid.sum_clipped_deep
