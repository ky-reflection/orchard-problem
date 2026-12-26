import research.phase86.GPWindow
import research.phase86.GPArcLoad

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section
variable {X : Finset Point} {R : Point → ℕ}

theorem slot_exists {S : Finset Point} (h : Support S X) : ∃ R, Slots X R := by
  obtain ⟨R,hr,hh⟩ := sections h
  exact ⟨R,hr,hh⟩

theorem Slots.load (h : Slots X R) {start : Finset Point} {Q : Point → Finset Point}
    {m L : ℕ} (available : ∀ p ∈ start, ∃ z D T, Block R X p z D m L T ∧ Q p ⊆ T)
    (x : ℝ) :
    (start.filter fun p =>
       ∃ a ∈ Q p, ∃ b ∈ Q p, a.1 ≤ x ∧ x ≤ b.1).card ≤ 3*m := by
  let U := start.filter fun p => ∃ a ∈ Q p, ∃ b ∈ Q p, a.1 ≤ x ∧ x ≤ b.1
  have sub (p : Point) (hp : p ∈ U) : p ∈ X := by
    obtain ⟨_,_,_,hb,_⟩ := available p (mem_filter.mp hp).1
    exact hb.sub hb.mem
  rw [← card_range 3]
  apply pay_const U (range 3) R m (fun p hp => mem_range.mpr (h.few p (sub p hp)))
  intro k _
  let V := U.filter (fun p => R p = k)
  by_cases hv : V.Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image V Prod.fst hv
    obtain ⟨hu,hr⟩ := mem_filter.mp hp
    obtain ⟨hs,_,_,b,hb,_,hxb⟩ := mem_filter.mp hu
    obtain ⟨_,_,T,ht,hq⟩ := available p hs
    rw [← ht.size]
    apply card_le_card
    intro q hq'
    have h₁ := hmin q hq'
    obtain ⟨hw,hk⟩ := mem_filter.mp hq'
    obtain ⟨hs',a,ha,_,_,hax,_⟩ := mem_filter.mp hw
    obtain ⟨_,_,_,ht',hw'⟩ := available q hs'
    exact ht.fill b (hq hb) q (sub q hw) (hk.trans hr.symm) h₁
      ((ht'.left a (hw' ha)).trans (hax.trans hxb))
  · change V.card ≤ m
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty]; exact Nat.zero_le _

theorem Slots.pairs (h : Slots X R) {start : Finset Point} {Q : Point → Finset Point}
    {m L : ℕ} (available : ∀ p ∈ start, ∃ z D T, Block R X p z D m L T ∧ Q p ⊆ T)
    (a b : Point) :
    (start.filter fun p => a ∈ Q p ∧ b ∈ Q p).card ≤ 3*m := by
  apply le_trans _ (h.load available a.1)
  apply card_le_card
  intro p hp
  obtain ⟨hp,ha,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,a,ha,a,ha,le_rfl,le_rfl⟩

#print axioms slot_exists
#print axioms Slots.load
#print axioms Slots.pairs
end
end OrchardAudit86.GP.Arc
