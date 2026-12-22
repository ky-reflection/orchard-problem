import Orchard.ArrangementRuns

/-!
# A tail bound from any linear allowance for the retained strips

A violation has more than a third of its pivots on no line of size
four or more. One such pivot pays at most three times the average
allowance. It must have a strip big enough to rule out both the line
alternatives and the exterior conic alternative. For the resulting
cubic, summing over exterior pivots bounds the complement by a
quadratic function of the allowance.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total total_le total_const)

variable {S : Finset Point} {C n L s : ℤ} {F : Form ℝ} {p : Point} {T : Finset Point}

private theorem coarse_size (hC : 10 ≤ C) (hn : 3*(C*C) ≤ n) :
    100 ≤ C*C ∧ 300 ≤ n ∧ 30*C ≤ n := by
  have hm := Int.mul_le_mul_of_nonneg_left hC (show 0 ≤ C by omega)
  constructor
  · linarith
  constructor <;> linarith

private theorem big_strip {v : Pivot} (hC : 10 ≤ C) (hn : 3*(C*C) ≤ n)
    (hv : v.Covers n) (hc : v.charge ≤ 3*C) :
    ∃ s ∈ v.sizes, 5*n ≤ 2*C*(s : ℤ) := by
  obtain ⟨_,hn₀,hn₁⟩ := coarse_size hC hn
  by_contra he
  have hs := total_le v.sizes (f := fun s => 2*C*(s : ℤ)) (g := fun _ => 5*n)
    (fun s hm => le_of_not_ge fun h => he ⟨s,hm,h⟩)
  rw [OrchardIncidence.sum_scale,total_const] at hs
  change 2*C*v.span ≤ v.count*(5*n) at hs
  have hu := Int.mul_le_mul_of_nonneg_left hv (show 0 ≤ 16*C by omega)
  have hh := Int.mul_le_mul_of_nonneg_right (show 16*C ≤ 5*n by omega) v.holes_nn
  have ht := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ 5*n by omega)
  have hp := Int.mul_pos (show 0 < C by omega) (show 0 < n-16 by omega)
  unfold Pivot.charge at ht
  linarith only [hu,hh,ht,hp,hs]

private theorem bigger_than_lines (hC : 10 ≤ C) (hn : 3*(C*C) ≤ n)
    (hL : 0 ≤ L) (hl : L*(L-1) ≤ 2*(n-4)) (hs : 5*n ≤ 2*C*s) : 2*L < s := by
  obtain ⟨_,hn₀,_⟩ := coarse_size hC hn
  by_contra he
  have hm := Int.mul_le_mul_of_nonneg_left (not_lt.mp he) (show 0 ≤ 2*C by omega)
  have hbig : n ≤ C*L := by linarith only [hn₀,hs,hm]
  have hsmall : 3*C ≤ L := Int.le_of_mul_le_mul_left
    (by linarith only [hn,hbig]) (show 0 < C by omega)
  have hh := Int.mul_le_mul_of_nonneg_left (show 2*C ≤ L-1 by omega) hL
  linarith only [hh,hl,hbig]

theorem clean_pivots (hv : Violates S) :
    S.card < 3*(S \ highPoints S).card := by
  have hh := highPoints_bound S
  have hb := hv.budget
  unfold defects at hb
  have he := card_sdiff_add_card_inter S (highPoints S)
  have hl := card_le_card (inter_subset_right (s₁ := S) (s₂ := highPoints S))
  omega

namespace System

variable (c : System S)

theorem total_charge :
    total c.pivots Pivot.charge = ∑ p ∈ S, (c.pivot p).charge := by
  rw [pivots,total,List.map_map,← List.sum_toFinset _ S.nodup_toList,toList_toFinset]
  rfl

theorem charge_nonneg (p : Point) : 0 ≤ (c.pivot p).charge := by
  have := (c.pivot p).count_nn
  have := (c.pivot p).holes_nn
  unfold Pivot.charge
  omega

theorem subset_charge {A : Finset Point} (ha : A ⊆ S) :
    ∑ p ∈ A, (c.pivot p).charge ≤ total c.pivots Pivot.charge := by
  rw [total_charge]
  exact sum_le_sum_of_subset_of_nonneg ha fun p _ _ => c.charge_nonneg p

theorem cheap_clean_pivot (hv : Violates S) (hC : 10 ≤ C)
    (hb : total c.pivots Pivot.charge ≤ C * (S.card : ℤ)) :
    ∃ p ∈ S, p ∉ highPoints S ∧ (c.pivot p).charge ≤ 3*C := by
  by_contra hn
  have hs : ∑ _p ∈ S \ highPoints S, 3*C ≤ ∑ p ∈ S \ highPoints S, (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hm,hh⟩ := mem_sdiff.mp hp
    exact le_of_not_ge fun he => hn ⟨p,hm,hh,he⟩
  have ht := hs.trans ((c.subset_charge sdiff_subset).trans hb)
  rw [sum_const,nsmul_eq_mul] at ht
  have hh := Int.mul_lt_mul_of_pos_left
    (show (S.card : ℤ) < 3*((S \ highPoints S).card : ℤ) by have := clean_pivots hv; omega)
    (show 0 < C by omega)
  linarith only [ht,hh]

/-- The estimate uses all exterior pivots, including those on high lines. -/
theorem exterior_product (hf : F.full) (hl : F.noLine) :
    8 * ((zeroSet S F).card : ℤ) * (offSet S F).card ≤ 9 * total c.pivots Pivot.charge := by
  have hsum : ∑ _p ∈ offSet S F, 8 * ((zeroSet S F).card : ℤ) ≤
      ∑ p ∈ offSet S F, 9 * (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    have := c.exterior hf hl hp
    have := (c.pivot p).holes_nn
    unfold Pivot.charge
    omega
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm ((offSet S F).card : ℤ)] at hsum
  exact hsum.trans (Int.mul_le_mul_of_nonneg_left
    (c.subset_charge (A := offSet S F) (filter_subset _ _)) (by decide))

theorem coarse_cubic (hv : Violates S) (hc : c.Paths) (hC : 10 ≤ C)
    (hn : 3*(C*C) ≤ (S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * (S.card : ℤ)) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ 5 * (S.card : ℤ) ≤ 2*C*(zeroSet S F).card := by
  have hn' := (coarse_size hC hn).2.1
  obtain ⟨p,hp,hh,ht⟩ := c.cheap_clean_pivot hv hC hb
  obtain ⟨s,hs,hu⟩ := big_strip hC hn (c.covers hp) ht
  obtain ⟨T,hT,rfl⟩ := c.mem_sizes.mp hs
  have hl := bigger_than_lines hC hn (show 0 ≤ (maxLine S : ℤ) by omega)
    (hv.maxLine_cap (by omega)) hu
  have h := hc p hp T hT
  have hn₂ : 2 ≤ S.card := by omega
  rcases h.classify with ⟨F,hF,hf⟩ | hlines | ⟨_,_,_,he,_⟩ | ⟨_,_,_,l,hil,_,_,hit⟩
  · refine ⟨F,hF.1,hf,hu.trans (Int.mul_le_mul_of_nonneg_left ?_ (by omega))⟩
    exact Int.ofNat_le.mpr (hF.card_lt hp h.subset).le
  · have := hlines.card_le hn₂ (h.subset.trans (erase_subset _ _))
    omega
  · exact (hh he).elim
  · have := h.pair_bound (Finset.Subset.refl T) l hit
    have := line_le_max hn₂ hil
    omega

theorem coarse_complement (hC : 10 ≤ C) (hn : 3*(C*C) ≤ (S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * (S.card : ℤ))
    (hf : F.full) (hl : F.noLine)
    (hs : 5 * (S.card : ℤ) ≤ 2*C*(zeroSet S F).card) :
    20 * ((offSet S F).card : ℤ) ≤ 9 * (C*C) := by
  have hn' := (coarse_size hC hn).2.1
  have hg := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ ((offSet S F).card : ℤ) by omega)
  have he := Int.mul_le_mul_of_nonneg_left ((c.exterior_product hf hl).trans
    (Int.mul_le_mul_of_nonneg_left hb (by decide))) (show 0 ≤ C by omega)
  exact Int.le_of_mul_le_mul_left (by linarith only [hg,he]) (show 0 < (S.card : ℤ) by omega)

theorem coarse_upper (hc : c.Paths) (hC : 10 ≤ C) (hn : 3*(C*C) ≤ (S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * (S.card : ℤ)) :
    triples S ≤ formula S.card := by
  by_contra he
  obtain ⟨F,hf,hl,hs⟩ := c.coarse_cubic (not_le.mp he) hc hC hn hb
  have hsmall := c.coarse_complement hC hn hb hf hl hs
  have hs₀ := (coarse_size hC hn).1
  have hs₁ := smooth_add_singular S F
  have hs₂ := singular_le_one (S := S) hl
  have hs₃ := zero_add_off S F
  have hs₄ := smooth_complement S F
  exact he (near_cubic_upper hf hl (by omega) (by omega))

end System

theorem ArrangementRuns.coarse_upper (c : ArrangementRuns S)
    (hC : 10 ≤ C) (hn : 3*(C*C) ≤ (S.card : ℤ))
    (hb : total c.system.pivots Pivot.charge ≤ C * (S.card : ℤ)) :
    triples S ≤ formula S.card := c.system.coarse_upper c.paths hC hn hb

end Orchard.RealRows

#print axioms Orchard.RealRows.clean_pivots
#print axioms Orchard.RealRows.System.total_charge
#print axioms Orchard.RealRows.System.exterior_product
#print axioms Orchard.RealRows.System.coarse_cubic
#print axioms Orchard.RealRows.System.coarse_complement
#print axioms Orchard.RealRows.System.coarse_upper
#print axioms Orchard.RealRows.ArrangementRuns.coarse_upper
