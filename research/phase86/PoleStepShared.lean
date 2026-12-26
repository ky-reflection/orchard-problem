import research.phase86.PoleStepWeave
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section

variable {S : Finset Point} {p q : Point} {h : ℕ} {seed : Arm S q p (h+1)}

theorem zeroWithin (m : ℕ) : Within m 0 := by omega
#print axioms zeroWithin

theorem shared_strip (hs : Spans S)
    (w : ∀ i, Within h i → Arm S (seed.Q i) q h) :
    ∃ D : Rows seed, (D.row 0 (zeroWithin h)).d.partners = (w 0 (zeroWithin h)).d.partners ∧
      ∀ i, Within h i → (D.row 0 (zeroWithin h)).R i = seed.R i := by
  obtain ⟨D,hd⟩ := Rows.orient_all hs w
  refine ⟨D,hd _ _,?_⟩
  intro i hi
  have e := D.sum_slot (zeroWithin h) hi (by simpa using hi)
  rwa [zero_add,D.getR (zeroWithin h)] at e

theorem shared_slots (hs : Spans S)
    (w : ∀ i, Within h i → Arm S (seed.Q i) q h) (i : ℤ) (hi : Within h i) :
    seed.R i ∈ seed.d.partners ∩ (w 0 (zeroWithin h)).d.partners := by
  obtain ⟨D,hd,hm⟩ := shared_strip hs w
  apply mem_inter.mpr
  constructor
  · exact Run.r_mem (seed.bound (i := i) (by unfold Within at *; omega))
  · rw [←hd,←hm i hi]
    exact Run.r_mem ((D.row 0 (zeroWithin h)).bound hi)

theorem shared_lower (hs : Spans S)
    (w : ∀ i, Within h i → Arm S (seed.Q i) q h) :
    2*h+1 ≤ (seed.d.partners ∩ (w 0 (zeroWithin h)).d.partners).card := by
  let I := Icc (-(h:ℤ)) (h:ℤ)
  rw [show 2*h+1 = I.card by rw [Int.card_Icc]; omega]
  apply card_le_card_of_injOn seed.R
  · exact fun i hi => shared_slots hs w i (mem_Icc.mp hi)
  · intro i hi j hj he
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    by_contra ne
    exact seed.other_distinct (i := i) (k := j) (by omega) (by omega) ne he

#print axioms shared_strip
#print axioms shared_slots
#print axioms shared_lower
end
end OrchardAudit86.Weave
