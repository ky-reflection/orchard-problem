import Orchard.SmallEven
import Orchard.KellyMoser

/-!
# Initial odd bounds and absence of high lines

For 17 and 19 points, the Kelly–Moser bound already gives the same
integer ordinary-line minima needed by the grid reduction. The
exceptional candidates are described before the grid enumeration.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
variable {S : Finset Point} {l : Set Point}

theorem ordinary_le_defects (S : Finset Point) : (ordinaryLines S).card ≤ defects S := by
  unfold defects
  omega

theorem high_cost (hl : l ∈ highLines S) : (ordinaryLines S).card + 6 ≤ defects S := by
  obtain ⟨hl', hc⟩ := mem_filter.mp hl
  unfold defects
  by_cases h : (pointsOn S l).card = 4
  · have h₁ : 0 < (linesOfSize S 4).card := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl', h⟩⟩
    omega
  · have h₁ : 5 ≤ (pointsOn S l).card := by omega
    have h₂ : (pointsOn S l).card.choose 2 ≤ richCost S :=
      single_le_sum (f := fun l => (pointsOn S l).card.choose 2)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hl', h₁⟩)
    have h₃ : 10 ≤ (pointsOn S l).card.choose 2 := Nat.choose_le_choose 2 h₁
    omega

theorem no_high_of_small_surplus (h : defects S < (ordinaryLines S).card + 6) :
    highLines S = ∅ :=
  eq_empty_of_forall_notMem fun _ hl => h.not_ge (high_cost hl)

namespace Small

theorem upper_17_42 (hn : S.card = 17) : triples S ≤ 42 := by
  by_contra! h
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := ordinary_le_defects S
  omega

theorem upper_19_54 (hn : S.card = 19) : triples S ≤ 54 := by
  by_contra! h
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := ordinary_le_defects S
  omega

theorem candidates_17 (hn : S.card = 17) (ht : 41 ≤ triples S) :
    highLines S = ∅ ∧
      ((triples S = 42 ∧ (ordinaryLines S).card = 10 ∧ 7 ≤ (isolated S).card) ∨
       (triples S = 41 ∧ (ordinaryLines S).card = 13 ∧ 4 ≤ (isolated S).card)) := by
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := upper_17_42 hn
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have hf : formula S.card ≤ triples S := by rw [hn]; exact (by decide : formula 17 ≤ 41).trans ht
  have hs := odd_isolated hf (by omega)
  have he := savings_eq hf
  rw [defects_eq_ordinary hh] at h₂ he
  exact ⟨hh, by omega⟩

theorem candidates_19 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    highLines S = ∅ ∧
      ((triples S = 54 ∧ (ordinaryLines S).card = 9 ∧ 10 ≤ (isolated S).card) ∨
       (triples S = 53 ∧ (ordinaryLines S).card = 12 ∧ 7 ≤ (isolated S).card)) := by
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := upper_19_54 hn
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have hf : formula S.card ≤ triples S := by rw [hn]; exact (by decide : formula 19 ≤ 53).trans ht
  have hs := odd_isolated hf (by omega)
  have he := savings_eq hf
  rw [defects_eq_ordinary hh] at h₂ he
  exact ⟨hh, by omega⟩

theorem upper_21_67 (hn : S.card = 21) : triples S ≤ 67 := by
  by_contra! h
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := ordinary_le_defects S
  omega

theorem upper_22_73 (hn : S.card = 22) : triples S ≤ 73 := by
  have h₁ := even_degree_bound (S := S) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  omega

theorem upper_23_81 (hn : S.card = 23) : triples S ≤ 81 := by
  by_contra! h
  have h₁ := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have h₂ := pair_equation S
  rw [hn] at h₂
  have h₃ := ordinary_le_defects S
  omega

end Small
end Orchard

#print axioms Orchard.Small.candidates_17
#print axioms Orchard.Small.candidates_19
#print axioms Orchard.Small.upper_17_42
#print axioms Orchard.Small.upper_19_54
#print axioms Orchard.Small.upper_21_67
#print axioms Orchard.Small.upper_22_73
#print axioms Orchard.Small.upper_23_81
