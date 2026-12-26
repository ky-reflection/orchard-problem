import research.phase86.GPReady

/-! Missing longitudinal arms. The threshold u controls the length of the
    whole run. The arm radius h+1 is controlled independently. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC Weave
open scoped Classical
noncomputable section
variable {S : Finset Point} {u h : ℕ} {p q : Point} {d : Run}

theorem missing_offset (valid : d.Valid S p) (traced : d.Traced S p)
    (hd : 2*u ≤ d.m) {i : ℕ} (hi : i < d.m) (miss : Missing S u h p (d.q i)) :
    i ∈ range (h+1) ∪ Ico (d.m-(h+1)) d.m := by
  by_cases ha : i < h+1
  · exact mem_union_left _ (mem_range.mpr ha)
  by_cases hb : d.m-(h+1) ≤ i
  · exact mem_union_right _ (mem_Ico.mpr ⟨hb,hi⟩)
  exact False.elim (miss.2 ⟨⟨d,i-1,
    ⟨valid,traced,by omega,by rw [show i-1+1=i by omega]⟩,by omega,by omega⟩,hd⟩)

theorem missing_strip (valid : d.Valid S p) (traced : d.Traced S p) (u h : ℕ) :
    ((S.filter (Missing S u h p)) ∩ d.partners).card ≤ 8*(u+h+1) := by
  by_cases hd : 2*u ≤ d.m
  · let I := range (h+1) ∪ Ico (d.m-(h+1)) d.m
    have hi : I.card ≤ 2*(h+1) := by
      apply le_trans (card_union_le _ _)
      rw [card_range,Nat.card_Ico]
      omega
    have hs : (S.filter (Missing S u h p)) ∩ d.partners ⊆ I.image d.q ∪ I.image d.r := by
      intro x hx
      obtain ⟨hm,hx⟩ := mem_inter.mp hx
      rcases Run.partners_cases hx with ⟨i,hi',rfl⟩|⟨i,hi',rfl⟩
      · exact mem_union_left _ (mem_image_of_mem d.q
          (missing_offset valid traced hd hi' (mem_filter.mp hm).2))
      · exact mem_union_right _ (mem_image_of_mem d.r
          (missing_offset valid.flip traced.flip hd hi' (mem_filter.mp hm).2))
    apply (card_le_card hs).trans
    apply ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans
    omega
  · apply (card_le_card (inter_subset_right (s₁ := S.filter (Missing S u h p))
      (s₂ := d.partners))).trans
    rw [valid.card]
    omega

theorem missing_row {c : ArrangementRuns S} (hc : Input S c) (hp : p ∈ S) (u h : ℕ) :
    ((S.filter (Missing S u h p)).card:ℤ) ≤ ((u+h+1:ℕ):ℤ)*(c.system.pivot p).charge := by
  let K := S.filter (Missing S u h p)
  have sub : K ⊆ S.erase p := by
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨hq'.1.symm,hq⟩
  have htot := OrchardLosses.total_le (c.system.strips p)
    (f := fun T => ((K ∩ T).card : ℤ)) (g := fun _ => ((8*(u+h+1):ℕ):ℤ)) (by
      intro T hT
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hT
      exact Int.ofNat_le.mpr (missing_strip (c.valid p hp e he) (hc.witnessed p hp e he).2 u h))
  rw [OrchardLosses.total_const] at htot
  have h₁ := (c.system.charge_subset sub).trans (add_le_add_left htot _)
  have hn := (c.system.pivot p).holes_nn
  have h₂ := mul_le_mul_of_nonneg_right
    (show (1:ℤ) ≤ ((u+h+1:ℕ):ℤ) by omega) hn
  rw [OrchardTail.Pivot.charge,System.count]
  change (K.card:ℤ) ≤ _
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem missing_total {c : ArrangementRuns S} (hc : Input S c) (u h : ℕ) :
    ∑ p ∈ S, (S.filter (Missing S u h p)).card ≤ 90*(u+h+1)*defects S := by
  have hr := sum_le_sum (s := S) (fun p hp => missing_row hc hp u h)
  rw [← mul_sum,← System.total_charge] at hr
  have hh := hr.trans (mul_le_mul_of_nonneg_left hc.charge (Int.natCast_nonneg _))
  rw [show ((u+h+1:ℕ):ℤ)*(90*(defects S:ℤ)) = 90*((u+h+1:ℕ):ℤ)*defects S by ring] at hh
  exact_mod_cast hh

theorem bad_subset (S : Finset Point) (p : Point) (u h : ℕ) :
    S.filter (Bad S u h p) ⊆ S.filter (Missing S u h p) ∪ row S (allSupports S) u p := by
  intro q hq
  obtain ⟨hq,hne,hbad⟩ := mem_filter.mp hq
  by_cases ex : ∃ D : Arm S p q (h+1), 2*u ≤ D.d.m
  · obtain ⟨D,hd⟩ := ex
    have hnot : ¬Clear S D.d := fun he => hbad ⟨D,hd,he⟩
    unfold Clear at hnot
    push Not at hnot
    obtain ⟨X,hX,sub⟩ := hnot
    have hx : q ∈ D.d.partners := by
      exact Eq.mp (congrArg (fun y => y ∈ D.d.partners) D.pivot)
        (Run.q_mem (D.bound (by omega : Within (h+1) 0)))
    exact mem_union_right _ (mem_filter.mpr ⟨hq,D.d,D.inside.valid,D.inside.traced,
      hd,hx,X,mem_all.mpr hX,sub⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hq,hne,ex⟩)

theorem bad_total {c : ArrangementRuns S} (hc : Input S c) (u h : ℕ) :
    ∑ p ∈ S, (S.filter (Bad S u h p)).card ≤ 90*(u+h+1)*defects S +
      ∑ p ∈ S, (row S (allSupports S) u p).card := by
  apply le_trans (sum_le_sum (s := S) (fun p _ =>
    (card_le_card (bad_subset S p u h)).trans (card_union_le _ _)))
  rw [sum_add_distrib]
  exact Nat.add_le_add_right (missing_total hc u h) _

#print axioms missing_offset
#print axioms missing_strip
#print axioms missing_row
#print axioms missing_total
#print axioms bad_subset
#print axioms bad_total
end
end OrchardAudit86.GP.Arc
