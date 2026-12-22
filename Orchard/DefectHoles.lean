import Orchard.Degrees
import Orchard.RichSpan

/-!
# Defect degrees as mandatory omissions

Every covered pair lies on an exact triple. This leaves the entire
defect neighbourhood inside the omissions at the same pivot.
A linear lower bound on the charge of each clean pivot can thus
retain part of its degree after summing over all pivots.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {p q : Point}

theorem System.exists_strip {L : List (Finset Point)} (hq : q ∈ System.union L) :
    ∃ T ∈ L, q ∈ T := by
  induction L with
  | nil => exact (notMem_empty _ hq).elim
  | cons T L ih =>
    rw [union] at hq
    rcases Finset.mem_union.mp hq with h|h
    · exact ⟨T,List.mem_cons_self,h⟩
    obtain ⟨U,hU,hu⟩ := ih h
    exact ⟨U,List.mem_cons_of_mem _ hU,hu⟩

namespace ArrangementRuns

variable (c : ArrangementRuns S)

theorem covered_regular (hp : p ∈ S) (hq : q ∈ c.system.covered p) :
    ∃ r, Regular S p q r := by
  obtain ⟨T,ht,h⟩ := System.exists_strip hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  obtain ⟨r,_,hr⟩ := (c.valid p hp d hd).pairs _ h
  exact ⟨r,hr⟩

theorem mandatory (hp : p ∈ S) : defectNeighbors S p ⊆ c.system.holes p := by
  intro q hq
  obtain ⟨_,hs,he,hn⟩ := mem_defectPairs.mp ((mem_defectNeighbors hp).mp hq)
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨he.symm,hs⟩,fun h => ?_⟩
  obtain ⟨r,hr⟩ := c.covered_regular hp h
  exact hn hr.card

theorem degree_le_holes (hp : p ∈ S) :
    (defectDegree S p : ℤ) ≤ (c.system.pivot p).holes := by
  rw [System.holes_card]
  exact Int.ofNat_le.mpr (card_le_card (c.mandatory hp))

theorem degree_charge {a b d : ℤ} (hb : 0 ≤ b) (hbd : b ≤ d)
    (hc : ∀ p ∈ S, p ∉ highPoints S →
      a + b * (defectDegree S p : ℤ) ≤ d * (c.system.pivot p).charge) :
    a * ((S.card : ℤ) - (highPoints S).card) + b * (2 * (defects S : ℤ)) ≤
      d * total c.system.pivots Pivot.charge := by
  have hh : ∀ p ∈ S, (if p ∈ highPoints S then 0 else a) + b * (defectDegree S p : ℤ) ≤
      d * (c.system.pivot p).charge := by
    intro p hp
    by_cases hg : p ∈ highPoints S
    · rw [ite_eq_left hg,zero_add]
      have hc' : (defectDegree S p : ℤ) ≤ (c.system.pivot p).charge := by
        have := c.degree_le_holes hp
        rw [Pivot.charge,System.count]
        omega
      exact mul_le_mul hbd hc' (by omega) (by omega)
    rw [ite_eq_right hg]
    exact hc p hp hg
  have ht := sum_le_sum hh
  have he : ∑ p ∈ S, (if p ∈ highPoints S then 0 else a) =
      a * ((S.card : ℤ) - (highPoints S).card) := by
    have heq (p : Point) : (if p ∈ highPoints S then 0 else a) =
        (if p ∉ highPoints S then a else 0) := by rw [ite_not]
    simp only [heq,← sum_filter]
    rw [show S.filter (fun p => p ∉ highPoints S) = S \ highPoints S by
      ext; simp only [mem_filter,mem_sdiff],sum_const,nsmul_eq_mul,clean_count,mul_comm]
  rw [sum_add_distrib,he,← mul_sum,← mul_sum,← Nat.cast_sum,sum_defectDegree,
    Nat.cast_mul,Nat.cast_ofNat] at ht
  rwa [System.total_charge]

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.ArrangementRuns.degree_le_holes
#print axioms Orchard.RealRows.ArrangementRuns.degree_charge
