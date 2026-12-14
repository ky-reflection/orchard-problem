import Orchard.MixedOff
import Orchard.OutsidePrice
import Orchard.StripRows

/-!
# Interior and exterior prices from the same strips

Use one strip on the target when available. Otherwise every
strip pays all its interior incidences. Exterior pairs are
deducted at their unique interior pivot.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.System
open OrchardPlane (Form)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S I T : Finset Point} {F : Form ℝ} {p : Point} (c : System S)

theorem interior_inter (hf : F.full) (hl : F.noLine) (hp : p ∈ zeroSet S F)
    (ht : T ∈ c.strips p) (hn : ¬ T ⊆ zeroSet S F) : (zeroSet S F ∩ T).card ≤ 8 := by
  have h := (mem_zeroSet.mp hp).1
  obtain ⟨G,hg⟩ := c.supported _ h _ ht
  exact hg.eight hf hl hp (c.partners _ h _ ht) hn

/-- A nonempty strip on the target through a zero has only smooth originals. -/
theorem strip_on_smooth (hpath : c.Paths) (hl : F.noLine) (hp : p ∈ zeroSet S F)
    (ht : T ∈ c.strips p) (hs : T ⊆ zeroSet S F) :
    p ∈ smoothSet S F ∧ T ⊆ smoothSet S F := by
  have h := hpath _ (mem_zeroSet.mp hp).1 _ ht
  have H (q : Point) (hq : q ∈ T) : p ∈ smoothSet S F ∧ q ∈ smoothSet S F := by
    obtain ⟨r,hr,he⟩ := h.pairs q hq
    have h₁ := (mem_zeroSet.mp hp).2
    have h₂ := (mem_zeroSet.mp (hs hq)).2
    have h₃ := (mem_zeroSet.mp (hs hr)).2
    exact ⟨he.smooth_first hl h₁ h₂ h₃,he.swap.smooth_first hl h₂ h₁ h₃⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide) h.size)
  exact ⟨(H q hq).1,fun t ht => (H t ht).2⟩

theorem smooth_inter (hpath : c.Paths) (hf : F.full) (hl : F.noLine)
    (hp : p ∈ smoothSet S F) (ht : T ∈ c.strips p) (hn : ¬ T ⊆ smoothSet S F) :
    (smoothSet S F ∩ T).card ≤ 8 := by
  have h : smoothSet S F ⊆ zeroSet S F := fun _ hm =>
    mem_zeroSet.mpr ⟨(mem_smoothSet.mp hm).1,(mem_smoothSet.mp hm).2.1⟩
  exact (card_le_card (inter_subset_inter_right h)).trans (c.interior_inter hf hl
    (h hp) ht fun hc => hn (c.strip_on_smooth hpath hl (h hp) ht hc).2)

theorem outside_smooth (hpath : c.Paths) (hf : F.full) (hl : F.noLine)
    (hp : p ∈ S \ smoothSet S F) :
    (8*((smoothSet S F).card:ℤ)+8) / 9 ≤ (c.pivot p).charge := by
  obtain ⟨hps,hpn⟩ := mem_sdiff.mp hp
  have h : smoothSet S F ⊆ zeroSet S F := fun _ hm =>
    mem_zeroSet.mpr ⟨(mem_smoothSet.mp hm).1,(mem_smoothSet.mp hm).2.1⟩
  have := card_le_card h
  by_cases hz : p ∈ zeroSet S F
  · have hsub : smoothSet S F ⊆ S.erase p := fun q hq =>
      mem_erase.mpr ⟨by rintro rfl; exact hpn hq,smoothSet_subset S F hq⟩
    have ht := OrchardLosses.total_le (c.strips p)
      (f := fun T => ((smoothSet S F ∩ T).card : ℤ)) (g := fun _ => 8) (by
        intro T ht
        apply Int.ofNat_le.mpr
        exact (card_le_card (inter_subset_inter_right h)).trans (c.interior_inter hf hl hz ht
          fun hc => hpn (c.strip_on_smooth hpath hl hz ht hc).1))
    rw [OrchardLosses.total_const] at ht
    have := c.charge_subset hsub
    rw [Pivot.charge,count]
    omega
  have := c.exterior_round hf hl (mem_offSet.mpr ⟨hps,fun he => hz (mem_zeroSet.mpr ⟨hps,he⟩)⟩)
  omega

theorem interior_pay (hpath : c.Paths) (hi : I ⊆ S) (hp : p ∈ I)
    (heights : ∀ T ∈ c.strips p, ¬ T ⊆ I → (I ∩ T).card ≤ 8) :
    min (((I).card : ℤ) - 1) ((((S \ I)).card : ℤ) + 8) ≤
      (c.pivot p).charge + (pairedOff S I p).card := by
  have hs := hi hp
  by_cases he : ∃ T ∈ c.strips p, T ⊆ I
  · apply le_trans (min_le_right _ _)
    have hsub : mixedOff S I p ⊆ S.erase p := by
      intro q hq
      obtain ⟨hq,h⟩ := mem_sdiff.mp (mem_sdiff.mp hq).1
      exact mem_erase.mpr ⟨by rintro rfl; exact h hp,hq⟩
    have ht := total_one_free (c.strips p)
      (fun T => ((mixedOff S I p ∩ T).card : ℤ)) 8 (by
        intro T ht
        by_cases hu : T ⊆ I
        · rw [mixed_disjoint hu,card_empty]; decide
        exact Int.ofNat_le.mpr
          (((hpath p hs T ht).mixed_le I).trans (heights _ ht hu))) (by
        obtain ⟨T,ht,hu⟩ := he
        exact ⟨T,ht,by rw [mixed_disjoint hu,card_empty,Nat.cast_zero]⟩)
    have hh : (mixedOff S I p).card + (pairedOff S I p).card = ((S \ I)).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have := c.charge_subset hsub
    rw [Pivot.charge,count]
    omega
  apply le_trans (min_le_left _ _)
  have hsub : (I).erase p ⊆ S.erase p :=
    erase_subset_erase _ hi
  have ht := OrchardLosses.total_le (c.strips p)
    (f := fun T => ((((I).erase p) ∩ T).card : ℤ)) (g := fun _ => 8) (by
      intro T ht
      apply Int.ofNat_le.mpr
      exact (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans
        (heights _ ht fun h => he ⟨_,ht,h⟩))
  rw [OrchardLosses.total_const] at ht
  have := c.charge_subset hsub
  have := card_erase_add_one hp
  rw [Pivot.charge,count]
  omega

theorem paired_price_exact (hpath : c.Paths) (hf : F.full) (hl : F.noLine) :
    let I := smoothSet S F
    let a := (I.card : ℤ)
    let k := ((S \ I).card : ℤ)
    ((8*a+8)/9)*k + a * min (a-1) (k+8) ≤ total c.pivots Pivot.charge +
      ∑ p ∈ I, ((pairedOff S I p).card : ℤ) := by
  intro I a k
  have hu : I ⊆ S := smoothSet_subset S F
  have hi := sum_le_sum (s := I) fun _ h =>
    c.interior_pay hpath hu h fun _ ht => c.smooth_inter hpath hf hl h ht
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hi
  have ho := sum_le_sum (s := S \ I) fun _ => c.outside_smooth hpath hf hl
  rw [sum_const,nsmul_eq_mul,mul_comm] at ho
  rw [total_charge,← sum_sdiff hu (f := fun p => (c.pivot p).charge)]
  unfold a k I at *
  omega

theorem paired_price (hpath : c.Paths) (hf : F.full) (hl : F.noLine) :
    let a := ((smoothSet S F).card : ℤ)
    let k := ((S \ smoothSet S F).card : ℤ)
    ((8*a+8)/9)*k + a * min (a-1) (k+8) - k*(k-1) ≤ total c.pivots Pivot.charge := by
  have := c.paired_price_exact hpath hf hl
  have := pairedOff_budget S (smoothSet S F)
  dsimp only at *
  omega

end Orchard.RealRows.System

#print axioms Orchard.RealRows.System.interior_inter
#print axioms Orchard.RealRows.System.outside_smooth
#print axioms Orchard.RealRows.System.interior_pay
#print axioms Orchard.RealRows.System.paired_price_exact
#print axioms Orchard.RealRows.System.paired_price
