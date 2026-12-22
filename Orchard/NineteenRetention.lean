import Orchard.EditFamily
import Orchard.NineteenBest
import Orchard.NineteenDisjoint

/-!
# Twenty-point sets retaining at least sixteen of the nineteen points

The upper bound uses only the incidence data of the particular seed
and the geometry of its exterior crossings. It does not assume a global
upper bound for nineteen points. Deleting one, two or three points and
replacing them by entirely new points gives separate bounds.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

/-- Conditions on a fixed seed. The exceptional vertex has degree at
least six, and all other vertices have degree at least eight. -/
structure Profile (S : Finset Point) : Prop where
  card : S.card = 19
  count : triples S = 52
  small : highLines S = ∅
  degree : ∃ c : Point, ∀ p ∈ S, 8 ≤ (incidentLines S p 3).card + if p = c then 2 else 0
  exterior : ∀ p ∉ S, (incidentLines S p 2).card ≤ 3 ∧
    (2 ≤ (incidentLines S p 2).card → incidentLines S p 3 = ∅)

variable {S D T : Finset Point}

theorem Profile.sum_lower (hs : Profile S) (hd : D ⊆ S) :
    8 * D.card ≤ (∑ d ∈ D, (incidentLines S d 3).card) + 2 := by
  obtain ⟨c, h⟩ := hs.degree
  suffices 8 * D.card ≤ (∑ d ∈ D, (incidentLines S d 3).card) +
      if c ∈ D then 2 else 0 by
    split_ifs at this <;> omega
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hn ih =>
    obtain ⟨hds, hsub⟩ := insert_subset_iff.mp hd
    have h₁ := ih hsub
    have h₂ := h d hds
    rw [card_insert_of_notMem hn, sum_insert hn]
    by_cases eq : d = c
    · subst d
      simp [hn] at h₁ h₂ ⊢
      omega
    · simp [eq, Ne.symm eq] at h₂ ⊢
      omega

theorem Profile.after_deletions (hs : Profile S) (hd : D ⊆ S) {p : Point} (hp : p ∉ S) :
    (incidentLines (S \ D) p 2).card ≤ max 3 (1 + D.card) := by
  obtain ⟨ho, ht⟩ := hs.exterior p hp
  by_cases h : 2 ≤ (incidentLines S p 2).card
  · have hh := incident_ordinary_subset (T := S \ D) sdiff_subset hs.small (ht h)
    exact (card_le_card hh).trans (ho.trans (le_max_left _ _))
  · have hc := (incident_sdiff_bounds hd (fun hd' => hp (hd hd')) (by decide : 2 ≤ 2)).1
    exact le_trans (by omega) (le_max_right _ _)

/-- Here k counts the old points actually missing from the final set.
Thus all k+1 inserted points are outside the original seed. -/
def editBound (k : ℕ) : ℕ :=
  (if k = 0 then 52 else 54 + k.choose 2 - 8*k) +
    (k+1) * max 3 (1+k) + (k+1).choose 2

theorem Profile.edit_upper (hs : Profile S) (ht : T.card = 20) :
    triples T ≤ editBound (S \ T).card := by
  let D := S \ T
  let P := T \ S
  have hd : D ⊆ S := sdiff_subset
  have hp : Disjoint P (S \ D) := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have hcard : P.card = D.card + 1 := by
    have h₁ := card_sdiff_add_card_inter S T
    have h₂ := card_sdiff_add_card_inter T S
    rw [inter_comm T S] at h₂
    have h₃ := hs.card
    unfold P D
    omega
  have he : S \ D ∪ P = T := by
    ext x
    simp only [D, P, mem_union, mem_sdiff]
    tauto
  have hr : triples (S \ D) ≤ if D.card = 0 then 52 else 54 + D.card.choose 2 - 8*D.card := by
    split
    · next he => rw [card_eq_zero.mp he, sdiff_empty, hs.count]
    · have h₁ := triples_sdiff_le hd hs.small
      have h₂ := hs.sum_lower hd
      rw [hs.count] at h₁
      omega
  have hu := triples_union_le hp (fun _ h => hs.after_deletions hd (mem_sdiff.mp h).2)
  rw [he, hcard] at hu
  exact hu.trans (Nat.add_le_add_right (Nat.add_le_add_right hr _) _)

/-- At retention 18 and 17 exactly, the bounds improve to 53 and 51. -/
theorem Profile.retention (hs : Profile S) (ht : T.card = 20) (h : 16 ≤ (S ∩ T).card) :
    triples T ≤ 55 := by
  have hc := card_sdiff_add_card_inter S T
  rw [hs.card] at hc
  apply (hs.edit_upper ht).trans
  have hcases : (S \ T).card = 0 ∨ (S \ T).card = 1 ∨
      (S \ T).card = 2 ∨ (S \ T).card = 3 := by omega
  rcases hcases with h₀ | h₁ | h₂ | h₃ <;> simp only [*] <;> decide

theorem Profile.retention_exact_18 (hs : Profile S) (ht : T.card = 20)
    (h : (S ∩ T).card = 18) : triples T ≤ 53 := by
  have hc := card_sdiff_add_card_inter S T
  rw [hs.card] at hc
  apply (hs.edit_upper ht).trans
  rw [show (S \ T).card = 1 by omega]
  decide

theorem Profile.retention_exact_17 (hs : Profile S) (ht : T.card = 20)
    (h : (S ∩ T).card = 17) : triples T ≤ 51 := by
  have hc := card_sdiff_add_card_inter S T
  rw [hs.card] at hc
  apply (hs.edit_upper ht).trans
  rw [show (S \ T).card = 2 by omega]
  decide

theorem degree_lower : ∀ i : Fin 19, 8 ≤ tripleDegree i + if i = 18 then 2 else 0 := by
  decide +kernel

variable {t : ℝ} (ht : cubic t = 0)
include ht

theorem profile : Profile (configuration t) where
  card := card_configuration ht
  count := triples_configuration ht
  small := no_high_lines ht
  degree := by
    refine ⟨point t 18, ?_⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    simp only [card_incident_triple ht, (injective ht).eq_iff]
    exact degree_lower i
  exterior := fun _ hp => ⟨incident_ordinary_le_three ht hp, incident_triple_eq_empty ht hp⟩

/-- Sharp for each lower limit 16, 17, 18, 19 on the number retained.
The exhibited set always retains all nineteen. -/
theorem best_retaining {m : ℕ} (hm : 16 ≤ m) (hm' : m ≤ 19) :
    IsGreatest {v : ℕ | ∃ T : Finset Point, T.card = 20 ∧
        m ≤ (configuration t ∩ T).card ∧ triples T = v} 55 := by
  constructor
  · refine ⟨insert extra (configuration t), ?_, ?_, insert_extra ht⟩
    · rw [card_insert_of_notMem (extra_outside ht), card_configuration ht]
    · rw [inter_eq_left.mpr (subset_insert _ _), card_configuration ht]
      exact hm'
  · rintro _ ⟨T, hc, hh, rfl⟩
    exact (profile ht).retention hc (hm.trans hh)

end Orchard.Nineteen

#print axioms Orchard.Nineteen.Profile.edit_upper
#print axioms Orchard.Nineteen.Profile.retention
#print axioms Orchard.Nineteen.profile
#print axioms Orchard.Nineteen.best_retaining
