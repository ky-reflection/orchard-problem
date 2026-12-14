import Orchard.OpeningRuns

/-!
# Credits for short consecutive runs of exact triple directions

At the beginning of each maximal good interval, the first failure
or the end of the sweep fixes the short length. Intervals of one,
two and three triple directions return six, four and two units.
This is separate from the full return for nontriple directions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (CreditFits Run System gapCost partition_credit)

def EndsAt (m : ℕ) (E : ℕ → Prop) (i : ℕ) : Prop := m ≤ i+1 ∨ ¬ E i

def shortValue (m : ℕ) (E : ℕ → Prop) (i : ℕ) : ℕ :=
  if i = 0 ∨ ¬ E (i-1) then
    if EndsAt m E i then 6 else
    if EndsAt m E (i+1) then 4 else
    if EndsAt m E (i+2) then 2 else 0
  else 0

theorem shortValue_le (m : ℕ) (E : ℕ → Prop) (i : ℕ) : shortValue m E i ≤ 6 := by
  unfold shortValue
  split_ifs <;> decide

theorem shortValue_bound {a b m : ℕ} {E : ℕ → Prop} (hb : b ≤ m)
    (h : ∀ i, a ≤ i → i+1 < b → E i) :
    shortValue m E a + min 8 ((b-a)*2) ≤ 8 := by
  have he (i : ℕ) (hi : a ≤ i) (ht : EndsAt m E i) : b ≤ i+1 := by
    rcases ht with ht | ht
    · omega
    · exact le_of_not_gt fun hh => ht (h i hi hh)
  unfold shortValue
  split_ifs with _ h₁ h₂ h₃
  · have := he _ le_rfl h₁
    omega
  · have := he _ (by omega) h₂
    omega
  · have := he _ (by omega) h₃
    omega
  all_goals omega

namespace Sweep

variable {S : Finset Point} {p : Point} (w : Sweep S p) (E : ℕ → Prop)

def short (i : ℕ) : ℕ :=
  if w.L i ∈ tripleLines S then shortValue w.m E i else 0

def shortTotal : ℕ := ∑ i ∈ range w.m, w.short E i

theorem short_fits (hp : p ∈ S) (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i)) :
    CreditFits w.m E w.block (fun i => w.isolated i + w.short E i) := by
  intro a b hb h
  by_cases hlong : a+2 ≤ b
  · have hreg (i : ℕ) (hi : i ∈ Ico a b) : w.L i ∈ tripleLines S := by
      obtain ⟨ha,hi⟩ := mem_Ico.mp hi
      have hh (j : ℕ) (hj : a ≤ j) (hj' : j+1 < b) : Patch S (w.A j) 0 :=
        hg j (by omega) (h j hj hj')
      obtain ⟨q,r,hr,he,_⟩ := w.name hlong hb hh ha hi
      rw [← he]
      exact mem_tripleLines.mpr ⟨⟨p,q,hr.pq,rfl⟩,hr.card⟩
    have hw : (∑ i ∈ Ico a b, (w.isolated i + w.short E i)) = shortValue w.m E a := by
      have ha : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl,by omega⟩
      rw [sum_eq_single_of_mem a ha]
      · simp [isolated,short,hreg a ha]
      · intro i hi hne
        have hpos : 0 < i := by have := (mem_Ico.mp hi).1; omega
        have ht : E (i-1) := by
          obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
          exact h _ (by omega) (by omega)
        simp [isolated,short,shortValue,hreg i hi,hpos.ne',ht]
    rw [hw]
    have hu : (∑ i ∈ Ico a b, (w.block i).card) ≤ (Ico a b).card * 2 := by
      apply sum_le_card_nsmul _ _ (2 : ℕ)
      intro i hi
      exact w.small_block hp i ((mem_Ico.mp hi).2.trans_le hb)
    rw [Nat.card_Ico] at hu
    have := shortValue_bound hb h
    split <;> omega
  · rw [ite_eq_right (by omega : ¬ a+5 ≤ b),← sum_add_distrib]
    have hu : (∑ i ∈ Ico a b, (w.isolated i + w.short E i + (w.block i).card)) ≤
        (Ico a b).card * 8 := by
      apply sum_le_card_nsmul _ _ (8 : ℕ)
      intro i hi
      by_cases ht : w.L i ∈ tripleLines S
      · have := w.small_block hp i ((mem_Ico.mp hi).2.trans_le hb)
        have := shortValue_le w.m E i
        rw [isolated,ite_eq_right (not_not.mpr ht),short,ite_eq_left ht]
        omega
      · simp [isolated,block,short,ht]
    rw [Nat.card_Ico] at hu
    omega

theorem short_runs_for {R : Run → Prop} (hp : p ∈ S) (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i))
    (hr : ∀ a b : ℕ, a+5 ≤ b → b ≤ w.m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, R d ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ d.partners) :
    ∃ L : List Run, (∀ v ∈ L, R v) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p +
        w.shortTotal E ≤ 8*(gapCost w.m E+1)+defectDegree S p := by
  obtain ⟨L,hL,hl⟩ := RealRows.partition_credit_for hp (w.short_fits E hp hg) w.all_blocks hr
  rw [sum_add_distrib,w.isolated_sum hp] at hl
  unfold shortTotal
  exact ⟨L,hL,by omega⟩

theorem short_runs (hp : p ∈ S) (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i))
    (hr : ∀ a b : ℕ, a+5 ≤ b → b ≤ w.m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ d.partners) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p +
        w.shortTotal E ≤ 8*(gapCost w.m E+1)+defectDegree S p :=
  w.short_runs_for E (R := fun d => d.Valid S p) hp hg hr

end Sweep
end Orchard.Dual

#print axioms Orchard.Dual.shortValue_bound
#print axioms Orchard.Dual.Sweep.short_fits
#print axioms Orchard.Dual.Sweep.short_runs
