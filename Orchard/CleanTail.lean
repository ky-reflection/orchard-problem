import Orchard.CoarseTail
import Orchard.RestoreUpper

/-!
# A tail allowance measured against clean pivots

Suppose the total charge is at most C times the number of originals
outside all lines of multiplicity at least four. One of these pivots
pays at most C. Its largest strip must be supported on an integral
cubic, with population a satisfying C a > 8 n. On writing k = n - a,
the exterior estimate gives 8 a k ≤ 9 C n. The quarter theorem bounds
the other end of the range by 6 k > n.

With C at least 48 this yields the explicit test
9 C³ ≤ 64 (C - 8) n. The more general ratio test also handles smaller
allowances without any division or rounding.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {C n L s a k U V : ℤ} {F : Form ℝ}

private theorem size_gap (hC : 10 ≤ C) (hn : 120 ≤ n) (hs : 9*(C*C) ≤ 64*n) :
    C < n-1 := by
  by_cases hx : 10 ≤ C-10
  · have hm := Int.mul_le_mul_of_nonneg_left hx (show 0 ≤ C by omega)
    linarith only [hs,hm,hC]
  · omega

private theorem large_partner_set {v : Pivot} (hn : C < n-1)
    (hv : v.Covers n) (hc : v.charge ≤ C) :
    ∃ s ∈ v.sizes, 8*(n-1) ≤ C*(s : ℤ) := by
  have hsome : ∃ s ∈ v.sizes, 8 < (s : ℤ) := by
    by_contra h
    have he := v.span_le (m := 8) (fun s hs => le_of_not_gt fun hg => h ⟨s,hs,hg⟩)
    unfold Pivot.charge at hc
    unfold Pivot.Covers at hv
    omega
  obtain ⟨t,ht,ht'⟩ := hsome
  have ht'' := List.mem_toFinset.mpr ht
  obtain ⟨s,hs,hmax⟩ := v.sizes.toFinset.exists_max_image (fun x => (x : ℤ)) ⟨t,ht''⟩
  refine ⟨s,List.mem_toFinset.mp hs,?_⟩
  have hu := v.span_le (m := (s : ℤ)) (fun i hi => hmax i (List.mem_toFinset.mpr hi))
  have he := Int.mul_le_mul_of_nonneg_right hc (show 0 ≤ (s : ℤ) by omega)
  have hh := Int.mul_le_mul_of_nonneg_right (ht'.le.trans (hmax t ht'')) v.holes_nn
  unfold Pivot.Covers at hv
  unfold Pivot.charge at he
  linarith only [hv,hu,he,hh]

private theorem line_too_short (hC : 10 ≤ C) (hn : 120 ≤ n) (hs : 9*(C*C) ≤ 64*n)
    (hL : 0 ≤ L) (hl : L*(L-1) ≤ 2*(n-4)) (ht : 8*(n-1) ≤ C*s) : 2*L < s := by
  have h₁ : 4*L ≤ n := by
    by_cases h : L ≤ 8
    · omega
    have := Int.mul_le_mul_of_nonneg_left (show 8 ≤ L-1 by omega) hL
    linarith
  have h₂ : 4*(L*L) ≤ 9*n-32 := by linarith only [h₁,hl]
  by_contra he
  have hm := Int.mul_le_mul_of_nonneg_left (not_lt.mp he) (show 0 ≤ C by omega)
  have h₃ : 4*(n-1) ≤ C*L := by linarith only [hm,ht]
  have h₄ := Int.mul_nonneg (sub_nonneg.mpr h₃) (show 0 ≤ C*L + 4*(n-1) by omega)
  have h₅ := Int.mul_le_mul_of_nonneg_right hs (Int.mul_nonneg hL hL)
  have h₆ := Int.mul_le_mul_of_nonneg_left h₂ (show 0 ≤ n by omega)
  linarith only [h₄,h₅,h₆,hn]

theorem highPoints_subset (S : Finset Point) : highPoints S ⊆ S := by
  intro q hq
  rcases mem_union.mp hq with h | h
  · obtain ⟨_,_,hm⟩ := mem_biUnion.mp h
    exact (mem_pointsOn.mp hm).1
  · obtain ⟨_,_,hm⟩ := mem_biUnion.mp h
    exact (mem_pointsOn.mp hm).1

theorem clean_count (S : Finset Point) :
    ((S \ highPoints S).card : ℤ) = (S.card : ℤ) - (highPoints S).card := by
  have := card_sdiff_add_card_eq_card (highPoints_subset S)
  omega

theorem quarter_complement (hv : Violates S) (hn : 120 ≤ S.card)
    (hf : F.full) (hl : F.noLine) : S.card < 6 * (offSet S F).card := by
  have h₁ := zero_add_off S F
  have h₂ := smooth_add_singular S F
  have h₃ := singular_le_one (S := S) hl
  have h₄ := smooth_complement S F
  by_contra he
  exact hv.not_ge (quarter_cubic_upper hf hl (by omega) (by omega))

namespace System

variable (c : System S)

theorem clean_pivot (hv : Violates S)
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    ∃ p ∈ S, p ∉ highPoints S ∧ (c.pivot p).charge ≤ C := by
  by_contra hn
  have hs : ∑ _p ∈ S \ highPoints S, (C+1) ≤ ∑ p ∈ S \ highPoints S, (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hm,hh⟩ := mem_sdiff.mp hp
    have ht : ¬ (c.pivot p).charge ≤ C := fun he => hn ⟨p,hm,hh,he⟩
    omega
  have ht := hs.trans ((c.subset_charge sdiff_subset).trans hb)
  rw [sum_const,nsmul_eq_mul,← clean_count,mul_add,mul_one,mul_comm _ C] at ht
  have := clean_pivots hv
  omega

theorem clean_cubic (hv : Violates S) (hc : c.Paths) (hC : 10 ≤ C)
    (hn : 120 ≤ S.card) (hs : 9*(C*C) ≤ 64*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ 8 * (S.card : ℤ) < C*(zeroSet S F).card := by
  obtain ⟨p,hp,hh,ht⟩ := c.clean_pivot hv hb
  obtain ⟨s,hs',hu⟩ := large_partner_set (size_gap hC (by omega) hs) (c.covers hp) ht
  obtain ⟨T,hT,rfl⟩ := c.mem_sizes.mp hs'
  have hl := line_too_short hC (by omega) hs (show 0 ≤ (maxLine S : ℤ) by omega)
    (hv.maxLine_cap (by omega)) hu
  have h := hc p hp T hT
  have hn₂ : 2 ≤ S.card := by omega
  rcases h.classify with ⟨F,hF,hf⟩ | hlines | ⟨_,_,_,he,_⟩ | ⟨_,_,_,l,hil,_,_,hit⟩
  · refine ⟨F,hF.1,hf,?_⟩
    have hs₁ : (T.card : ℤ)+1 ≤ (zeroSet S F).card := by have := hF.card_lt hp h.subset; omega
    have hx := Int.mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ C by omega)
    linarith only [hu,hx,hC]
  · have := hlines.card_le hn₂ (h.subset.trans (erase_subset _ _))
    omega
  · exact (hh he).elim
  · have := h.pair_bound (Finset.Subset.refl T) l hit
    have := line_le_max hn₂ hil
    omega

private theorem scaled_size (hU : 6*V ≤ U) (hV : 0 < V) (hn : 0 < n)
    (hs : 9*U*(C*C) ≤ 64*(U-V)*n) : 9*(C*C) ≤ 64*n := by
  have := Int.mul_pos hV hn
  exact Int.le_of_mul_le_mul_left (by linarith only [hs,this]) (show 0 < U by omega)

private theorem scaled_impossible (hC : 10 ≤ C) (hU : 6*V ≤ U) (hV : 0 < V) (hn : 0 < n)
    (hs : 9*U*(C*C) ≤ 64*(U-V)*n)
    (ht : 9*C*(U*U) ≤ 8*V*(U-V)*n)
    (he : a+k = n) (ha : 8*n < C*a) (hk : n < 6*k) (hp : 8*a*k ≤ 9*C*n) : False := by
  have hu : 0 < U := by omega
  have hkp : 0 < k := by omega
  have hm : 64*k < 9*(C*C) := by
    have h₁ := Int.mul_lt_mul_of_pos_right ha hkp
    have h₂ := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ C by omega)
    by_contra h
    have h₃ := Int.mul_le_mul_of_nonneg_left (not_lt.mp h) hn.le
    linarith only [h₁,h₂,h₃]
  subst n
  have ha' : V*(a+k) < U*a := by
    have := Int.mul_lt_mul_of_pos_left hm hu
    linarith only [hs,this]
  have hk' : V*(a+k) < U*k := by
    have h₁ := Int.mul_lt_mul_of_pos_left hk hV
    have h₂ := Int.mul_le_mul_of_nonneg_right hU hkp.le
    linarith only [h₁,h₂]
  have hprod := Int.mul_pos (sub_pos.mpr ha') (sub_pos.mpr hk')
  have hleft := Int.mul_le_mul_of_nonneg_left hp (Int.mul_nonneg hu.le hu.le)
  have hright := Int.mul_le_mul_of_nonneg_right ht hn.le
  linarith only [hprod,hleft,hright]

theorem clean_scaled (hc : c.Paths) (hC : 10 ≤ C) (hn : 120 ≤ S.card)
    (hU : 6*V ≤ U) (hV : 0 < V)
    (hs : 9*U*(C*C) ≤ 64*(U-V)*(S.card : ℤ))
    (ht : 9*C*(U*U) ≤ 8*V*(U-V)*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    triples S ≤ formula S.card := by
  by_contra he
  have hv : Violates S := not_le.mp he
  have hn' : 0 < (S.card : ℤ) := by omega
  obtain ⟨F,hf,hl,ha⟩ := c.clean_cubic hv hc hC hn (scaled_size hU hV hn' hs) hb
  have hk : (S.card : ℤ) < 6*((offSet S F).card : ℤ) := by
    have := quarter_complement hv hn hf hl
    omega
  have h₁ := zero_add_off S F
  have h₂ := c.exterior_product hf hl
  have h₃ : total c.pivots Pivot.charge ≤ C * (S.card : ℤ) :=
    hb.trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  exact scaled_impossible hC hU hV hn' hs ht (by omega) ha hk (by linarith only [h₂,h₃])

theorem clean_exact (hc : c.Paths) (hC : 48 ≤ C) (hn : 120 ≤ S.card)
    (hs : 9*C*C*C ≤ 64*(C-8)*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    triples S ≤ formula S.card := by
  apply c.clean_scaled (U := C) (V := 8) hc (by omega) hn (by omega) (by decide) _ _ hb
  · linarith only [hs]
  · linarith only [hs]

theorem clean_ratio (R : ℤ) (hc : c.Paths) (hC : 10 ≤ C) (hn : 120 ≤ S.card)
    (hR : 6 ≤ R) (hs : 9*R*(C*C) ≤ 64*(R-1)*(S.card : ℤ))
    (ht : 9*C*(R*R) ≤ 8*(R-1)*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    triples S ≤ formula S.card :=
  c.clean_scaled (U := R) (V := 1) hc hC hn (by omega) (by decide) hs ht hb

theorem clean_upper (hc : c.Paths) (hC : 10 ≤ C) (hn : 13*C ≤ (S.card : ℤ))
    (hs : C*C ≤ 6*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    triples S ≤ formula S.card := by
  apply c.clean_ratio 10 hc hC (by omega) (by decide) _ _ hb
  · linarith only [hs,hn,hC]
  · linarith only [hn,hC]

theorem clean_seven (hc : c.Paths) (hC : 10 ≤ C) (hn : 74*C ≤ (S.card : ℤ))
    (hs : C*C ≤ 7*(S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    triples S ≤ formula S.card := by
  apply c.clean_ratio 64 hc hC (by omega) (by decide) _ _ hb
  · linarith only [hs,hn,hC]
  · linarith only [hn,hC]

end System
end Orchard.RealRows

#print axioms Orchard.RealRows.quarter_complement
#print axioms Orchard.RealRows.System.clean_pivot
#print axioms Orchard.RealRows.System.clean_cubic
#print axioms Orchard.RealRows.System.clean_scaled
#print axioms Orchard.RealRows.System.clean_exact
#print axioms Orchard.RealRows.System.clean_ratio
#print axioms Orchard.RealRows.System.clean_upper
#print axioms Orchard.RealRows.System.clean_seven
