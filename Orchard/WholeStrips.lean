import Orchard.CleanTail

/-!
# Whole numbers of strips

A price below 8(t+1) permits at most t strips. Seven residual
units can pay for at most seven omitted partners. Using the
largest strip also absorbs any unused multiple of eight.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {C n L s t m a k : ℤ} {F : Form ℝ} {p : Point}

theorem whole_strip {v : Pivot} (_ht : 9 ≤ t) (hn : 8*t+8 < n)
    (hv : v.Covers n) (hc : v.charge < 8*(t+1)) :
    ∃ s ∈ v.sizes, n-8 ≤ t*(s : ℤ) := by
  have hsome : ∃ s ∈ v.sizes, 8 < (s : ℤ) := by
    by_contra h
    have he := v.span_le (m := 8) (fun s hs => le_of_not_gt fun hg => h ⟨s,hs,hg⟩)
    unfold Pivot.charge at hc
    unfold Pivot.Covers at hv
    omega
  obtain ⟨r,hr,hr'⟩ := hsome
  obtain ⟨s,hs,hmax⟩ := v.sizes.toFinset.exists_max_image (fun x => (x : ℤ))
    ⟨r,List.mem_toFinset.mpr hr⟩
  have hu := v.span_le (m := (s : ℤ)) (fun i hi => hmax i (List.mem_toFinset.mpr hi))
  have hh := hmax r (List.mem_toFinset.mpr hr)
  have := v.holes_nn
  unfold Pivot.charge at hc
  have hm := Int.mul_nonneg (show 0 ≤ t-v.count by omega) (show 0 ≤ (s : ℤ)-8 by omega)
  unfold Pivot.Covers at hv
  exact ⟨s,List.mem_toFinset.mp hs,by linarith⟩

theorem whole_line (ht : 9 ≤ t) (hn : 8*t*t + 2*t + 8 < n)
    (hL : 0 ≤ L) (hl : L*(L-1) ≤ 2*(n-4)) (hs : n-8 ≤ t*s) :
    2*L < s := by
  by_contra! he
  have hu := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ t by omega)
  by_cases hh : L ≤ 4*t+1
  · have := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*t by omega)
    linarith
  have hm := Int.mul_le_mul_of_nonneg_left (show 4*t+1 ≤ L-1 by omega) hL
  linarith

namespace System

variable (c : System S)

/-- This individual pivot version does not assume an average price. -/
theorem whole_cubic (hv : Violates S) (hc : c.Paths) (ht : 9 ≤ t)
    (hn : 8*t*t + 2*t + 8 < (S.card : ℤ)) (hp : p ∈ S) (hh : p ∉ highPoints S)
    (hb : (c.pivot p).charge < 8*(t+1)) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ (S.card : ℤ) < t*(zeroSet S F).card := by
  have h₀ := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ t by omega)
  have hn₂ : 8*t+8 < (S.card : ℤ) := by linarith
  obtain ⟨s,hs,hu⟩ := whole_strip ht hn₂ (c.covers hp) hb
  obtain ⟨T,hT,rfl⟩ := c.mem_sizes.mp hs
  have hl := whole_line ht hn (show 0 ≤ (maxLine S : ℤ) by omega)
    (hv.maxLine_cap (by omega)) hu
  have h := hc p hp T hT
  have h₂ : 2 ≤ S.card := by omega
  rcases h.classify with ⟨F,hF,hf⟩ | hlines | ⟨_,_,_,he,_⟩ | ⟨_,_,_,l,hil,_,_,hit⟩
  · refine ⟨F,hF.1,hf,?_⟩
    have hs₁ : (T.card : ℤ)+1 ≤ (zeroSet S F).card := by have := hF.card_lt hp h.subset; omega
    have hx := Int.mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ t by omega)
    linarith only [hu,hx,ht]
  · have := hlines.card_le h₂ (h.subset.trans (erase_subset _ _))
    omega
  · exact (hh he).elim
  · have := h.pair_bound (Finset.Subset.refl T) l hit
    have := line_le_max h₂ hil
    omega

theorem interior_exterior (hf : F.full) (hl : F.noLine) (hm : 0 ≤ m)
    (hC : m ≤ C) (hg : ∀ p ∈ S, p ∉ highPoints S → m ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    8 * ((zeroSet S F).card : ℤ) * (offSet S F).card + 9 * m * (zeroSet S F).card ≤
      9 * C * (S.card : ℤ) := by
  let A := zeroSet S F \ highPoints S
  let B := offSet S F
  have ha : ∑ _p ∈ A, m ≤ ∑ p ∈ A, (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hp
    exact hg p (mem_zeroSet.mp hz).1 hn
  have hk : ∑ _p ∈ B, 8 * ((zeroSet S F).card : ℤ) ≤
      ∑ p ∈ B, 9 * (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    have := c.exterior hf hl hp
    have := (c.pivot p).holes_nn
    unfold Pivot.charge
    omega
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_offSet.mp hq).2 (mem_zeroSet.mp (mem_sdiff.mp hp).1).2
  have hs : A ∪ B ⊆ S := union_subset (sdiff_subset.trans (filter_subset _ _)) (filter_subset _ _)
  have hu := (c.subset_charge hs).trans hb
  rw [sum_union hd] at hu
  rw [sum_const,nsmul_eq_mul] at ha
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hk
  have hsize : ((zeroSet S F).card : ℤ) ≤ A.card + ((highPoints S).card : ℤ) := by
    have hh := card_sdiff_add_card_inter (zeroSet S F) (highPoints S)
    have hi := card_le_card (inter_subset_right (s₁ := zeroSet S F) (s₂ := highPoints S))
    unfold A
    omega
  have h₁ := Int.mul_le_mul_of_nonneg_left hsize hm
  have h₂ := Int.mul_le_mul_of_nonneg_right hC (show 0 ≤ ((highPoints S).card : ℤ) by omega)
  unfold B at *
  linarith only [ha,hk,hu,h₁,h₂]

end System
end Orchard.RealRows

#print axioms Orchard.RealRows.whole_strip
#print axioms Orchard.RealRows.whole_line
#print axioms Orchard.RealRows.System.whole_cubic
#print axioms Orchard.RealRows.System.interior_exterior
