import research.phase86.GPMissing
import research.phase86.GPCloud

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC Weave
open scoped Classical
noncomputable section
variable {S : Finset Point} {u h : ℕ}

theorem centers_sub (S : Finset Point) (u h : ℕ) :
    centers S u h ⊆ tripleLines S := filter_subset _ _

theorem centers_arms {l : Set Point} (hl : l ∈ centers S u h) {p q : Point}
    (hp : p ∈ pointsOn S l) (hq : q ∈ pointsOn S l) (hne : p ≠ q) :
    Ready S u h p q := (mem_filter.mp hl).2 p hp q hq hne

theorem centers_count (S : Finset Point) (u h : ℕ) :
    (tripleLines S \ centers S u h).card ≤ ∑ p ∈ S, (trouble S u h p).card := by
  let rows := fun p => (trouble S u h p).image (line p)
  have sub : tripleLines S \ centers S u h ⊆ S.biUnion rows := by
    intro l hl
    obtain ⟨hl,hbad⟩ := mem_sdiff.mp hl
    have hn : ¬∀ p ∈ pointsOn S l, ∀ q ∈ pointsOn S l, p ≠ q → Ready S u h p q :=
      fun he => hbad (mem_filter.mpr ⟨hl,he⟩)
    push Not at hn
    obtain ⟨p,hp,q,hq,ne,hnot⟩ := hn
    obtain ⟨hp,hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hq,hql⟩ := mem_pointsOn.mp hq
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,ne,hnot⟩,
      (line_unique (mem_tripleLines.mp hl).1 hpl hql ne).symm⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

theorem centers_bound {c : ArrangementRuns S} (hc : Input S c) (u h : ℕ) :
    (tripleLines S \ centers S u h).card ≤ (1+4*(2*h+1)) *
      (90*(u+h+1)*defects S + ∑ p ∈ S, (row S (allSupports S) u p).card) := by
  apply (centers_count S u h).trans
  apply (sum_le_sum (fun p (_ : p ∈ S) => trouble_row hc.spans u h p)).trans
  have swap : (∑ p ∈ S, (S.filter (fun y => Bad S u h y p)).card) =
      ∑ p ∈ S, (S.filter (Bad S u h p)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [sum_add_distrib,← mul_sum,swap,← one_add_mul]
  exact Nat.mul_le_mul_left _ (bad_total hc u h)

theorem centers_tail {c : ArrangementRuns S} (hc : Input S c) (hn : 1 ≤ S.card)
    {Q : Finset Point → Point → Finset Point} {R : SlotsOf} {m L A P M : ℕ}
    (pkt : Packets S (allSupports S) (launch S R m L) Q A P)
    (hs : ∀ X ∈ allSupports S, Slots X (R X))
    (small : ∀ X, Support S X → X.card ≤ M)
    (hm : 1 ≤ m) (hl : 10000*m ≤ L) (hu : 5000*m ≤ u) (h : ℕ) :
    u*(tripleLines S \ centers S u h).card ≤ (1+4*(2*h+1)) *
      (90*u*(u+h+1)*defects S + 32*arcK A P*(S.card*M*u + S.card^2)) := by
  have cost := nonlinear_rows hc.spans hn pkt hs (fun X hx =>
    small X (mem_all.mp hx)) hm hl hu
  apply (Nat.mul_le_mul_left u (centers_bound hc u h)).trans
  rw [← mul_assoc,Nat.mul_comm u,mul_assoc,mul_add u]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (le_of_eq (by ring)) cost

#print axioms centers_sub
#print axioms centers_arms
#print axioms centers_count
#print axioms centers_bound
#print axioms centers_tail
end
end OrchardAudit86.GP.Arc
