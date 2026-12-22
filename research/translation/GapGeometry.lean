import research.translation.StrongOrchard

/-! Coarse geometric input for the next defect interval. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Rigidity
open OrchardTail (Pivot)
open OrchardLosses (total total_le total_const)
open Orchard.Dual (Spans lineExcess ordinary_lower)
variable {S : Finset Point}

theorem gap_geometry (hn : 50000 ≤ S.card) (hd : 2*defects S ≤ 3*S.card) :
    ∃ C : ProjectiveCubic.Curve, (S \ smoothSet S C.F).card ≤ 200 := by
  have hs : Spans S := by
    apply Orchard.Dual.spans_of_triple (by omega)
    have := pair_equation S
    have := Nat.mul_le_mul_left S.card (show 4 ≤ S.card-1 by omega)
    omega
  have hl : 120 * maxLine S < S.card := by
    by_contra! h
    unfold maxLine at h
    obtain ⟨l,hl,heq⟩ := exists_mem_eq_sup (lines S)
      (show (lines S).Nonempty by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at h
        change S.card ≤ 120*0 at h
        omega) (fun l => (pointsOn S l).card)
    rw [heq] at h
    have he := card_le_card (offDiag_subset_defect (S := S) (mem_lines.mp hl).1 (by omega))
    rw [offDiag_card,card_defectPairs] at he
    have := Nat.mul_le_mul_left (pointsOn S l).card (show 400 ≤ (pointsOn S l).card by omega)
    omega
  obtain ⟨c,_,hc⟩ := Votes.real_budget hs (by omega)
  have hfour : (linesOfSize S 4).card ≤ lineExcess S := by
    have sub : linesOfSize S 4 ⊆ highLines S := by
      intro l hl
      obtain ⟨h,h'⟩ := (mem_linesOfSize (by decide : 2 ≤ 4)).mp hl
      exact mem_highLines.mpr ⟨h,by omega⟩
    have h := sum_le_sum_of_subset (f := fun l => (pointsOn S l).card-3) sub
    have he := sum_le_sum (s := linesOfSize S 4) (f := fun _ => 1)
      (g := fun l => (pointsOn S l).card-3) fun l h => by
        rw [((mem_linesOfSize (by decide : 2 ≤ 4)).mp h).2]
    simpa [lineExcess] using he.trans h
  have hx : 7*(highPoints S).card ≤ 6*S.card := by
    have := highPoints_bound S
    have := ordinary_lower hs
    unfold defects at hd
    omega
  have hp : ∃ p ∈ S, p ∉ highPoints S ∧ (c.system.pivot p).charge ≤ 405 := by
    by_contra! h
    have he : ∑ _p ∈ S \ highPoints S, (406 : ℤ) ≤
        ∑ p ∈ S \ highPoints S, (c.system.pivot p).charge := by
      apply sum_le_sum
      intro p hp
      have := h p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
      omega
    have ht := he.trans (c.system.subset_charge sdiff_subset)
    rw [sum_const,nsmul_eq_mul] at ht
    have := card_sdiff_add_card_inter S (highPoints S)
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := highPoints S))
    omega
  obtain ⟨p,hp,hclean,hcost⟩ := hp
  have big : ∃ T ∈ c.system.strips p, S.card ≤ 60*T.card := by
    by_contra! he
    have ht := total_le (c.system.strips p)
      (f := fun T => (((S.erase p ∩ T).card) : ℤ))
      (g := fun _ => ((S.card/60 : ℕ) : ℤ)) (by
        intro T ht
        have := he T ht
        have := card_le_card (inter_subset_right (s₁ := S.erase p) (s₂ := T))
        omega)
    rw [total_const] at ht
    have hc' := c.system.charge_subset (p := p) (Subset.refl (S.erase p))
    rw [card_erase_of_mem hp] at hc'
    have := (c.system.pivot p).holes_nn
    have hnn := (c.system.pivot p).count_nn
    unfold Pivot.charge at hcost
    rw [System.count] at hcost hnn
    have := Int.mul_le_mul_of_nonneg_right
      (show ((c.system.strips p).length : ℤ) ≤ 50 by omega)
      (Int.natCast_nonneg (S.card/60))
    omega
  obtain ⟨T,hT,hsize⟩ := big
  have path := c.paths p hp T hT
  have hfree : ∃ F, Supports p T F ∧ F.noLine := by
    rcases path.classify with ⟨F,h,l⟩|ht|⟨_,_,_,he,_⟩|⟨_,_,_,l,hil,_,_,hit⟩
    · exact ⟨F,h,l⟩
    · have := ht.card_le (by omega : 2 ≤ S.card) (path.subset.trans (erase_subset _ _))
      omega
    · exact (hclean he).elim
    · have := path.pair_bound (Subset.refl T) l hit
      have := line_le_max (by omega : 2 ≤ S.card) hil
      omega
  obtain ⟨F,hf,hno⟩ := hfree
  have hf' := hf.card_lt hp path.subset
  have hd' : (offSet S F).card < 200 := by
    by_contra! ho
    have hm := mul_nonneg (show (0 : ℤ) ≤ (zeroSet S F).card-200 by omega)
      (show (0 : ℤ) ≤ (offSet S F).card-200 by omega)
    have hz : ((zeroSet S F).card : ℤ) + (offSet S F).card = S.card := by
      exact_mod_cast zero_add_off S F
    have he : total c.system.pivots Pivot.charge ≤ 135*(S.card : ℤ) := by omega
    have hn' : (50000:ℤ) ≤ S.card := by omega
    linarith only [hm,hz,he,hn',c.system.exterior_product hf.1 hno]
  refine ⟨⟨F,hf.1,hno⟩,?_⟩
  change (S \ smoothSet S F).card ≤ 200
  rw [smooth_complement]
  have := singular_le_one (S := S) hno
  omega

#print axioms gap_geometry
end Orchard.RealRows.Rigidity
