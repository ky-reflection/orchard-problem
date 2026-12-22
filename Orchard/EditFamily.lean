import Orchard.EditPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Deleting and inserting finite families

Away from the points being changed, each edit can affect the multiplicity
of a single line through a fixed point. During a sequence of edits the
total correction is therefore bounded by the number of pairs of edits.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {S T D P : Finset Point} {p : Point} {m : ℕ}

theorem highLines_empty_of_subset (h : T ⊆ S) (hh : highLines S = ∅) :
    highLines T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨hil, hcl⟩ := mem_highLines.mp hl
  have hc : (pointsOn T l).card ≤ (pointsOn S l).card :=
    card_le_card (filter_subset_filter _ h)
  have he := mem_highLines.mpr ⟨hil, hcl.trans hc⟩
  simp [hh] at he

theorem incident_ordinary_subset (h : T ⊆ S) (hh : highLines S = ∅)
    (he : incidentLines S p 3 = ∅) : incidentLines T p 2 ⊆ incidentLines S p 2 := by
  intro l hl
  obtain ⟨⟨hil, hcl⟩, hp⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hl
  have hc : (pointsOn T l).card ≤ (pointsOn S l).card :=
    card_le_card (filter_subset_filter _ h)
  have h₃ : (pointsOn S l).card ≠ 3 := by
    intro h'
    have hm : l ∈ incidentLines S p 3 :=
      (mem_incidentLines (by decide : 2 ≤ 3)).mpr ⟨⟨hil, h'⟩, hp⟩
    simp [he] at hm
  have h₄ : ¬ 4 ≤ (pointsOn S l).card := by
    intro h'
    have hm := mem_highLines.mpr ⟨hil, h'⟩
    simp [hh] at hm
  exact (mem_incidentLines (by decide : 2 ≤ 2)).mpr ⟨⟨hil, by omega⟩, hp⟩

/-- For a point outside the family of edits, both changes are bounded. -/
theorem incident_union_bounds (hd : Disjoint P S) (hp : p ∉ P) (hm : 2 ≤ m) :
    (incidentLines (S ∪ P) p m).card ≤ (incidentLines S p m).card + P.card ∧
    (incidentLines S p m).card ≤ (incidentLines (S ∪ P) p m).card + P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    obtain ⟨hqs, hd'⟩ := disjoint_insert_left.mp hd
    rw [mem_insert, not_or] at hp
    have h := ih hd' hp.2
    have hq' : q ∉ S ∪ P := by simp [hqs, hq]
    have hstep := card_incidentLines_insert hq' (Ne.symm hp.1) hm
    rw [union_insert, card_insert_of_notMem hq]
    split_ifs at hstep <;> omega

theorem incident_sdiff_bounds (hd : D ⊆ S) (hp : p ∉ D) (hm : 2 ≤ m) :
    (incidentLines (S \ D) p m).card ≤ (incidentLines S p m).card + D.card ∧
    (incidentLines S p m).card ≤ (incidentLines (S \ D) p m).card + D.card := by
  have h := incident_union_bounds (S := S \ D) disjoint_sdiff_self_right hp hm
  rw [sdiff_union_of_subset hd] at h
  exact h.symm

/-- Distinct deletions can destroy the same original triple.
The sum of original degrees counts all losses with this possible overlap. -/
theorem triples_sdiff_le (hd : D ⊆ S) (hh : highLines S = ∅) :
    triples (S \ D) + ∑ d ∈ D, (incidentLines S d 3).card ≤
      triples S + D.card.choose 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hn ih =>
    obtain ⟨hds, hsub⟩ := insert_subset_iff.mp hd
    have h := ih hsub
    have hc := (incident_sdiff_bounds hsub hn (by decide : 2 ≤ 3)).2
    have hl := triples_erase_of_no_high (mem_sdiff.mpr ⟨hds, hn⟩)
      (highLines_empty_of_subset sdiff_subset hh)
    rw [sdiff_insert, sum_insert hn, card_insert_of_notMem hn,
      Nat.choose_succ_succ' _ 1, Nat.choose_one_right, show 1+1 = 2 by rfl]
    omega

/-- Each added point creates at most its original ordinary-line count
plus one for each point that has already been added. -/
theorem triples_union_le {cap : ℕ} (hd : Disjoint P S)
    (hcap : ∀ p ∈ P, (incidentLines S p 2).card ≤ cap) :
    triples (S ∪ P) ≤ triples S + P.card * cap + P.card.choose 2 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    obtain ⟨hps, hd'⟩ := disjoint_insert_left.mp hd
    have h := ih hd' (fun q hq => hcap q (mem_insert_of_mem hq))
    have h₀ := hcap p (mem_insert_self _ _)
    have h₁ := (incident_union_bounds hd' hn (by decide : 2 ≤ 2)).1
    have h₂ := triples_insert (show p ∉ S ∪ P by simp [hps, hn])
    rw [union_insert, card_insert_of_notMem hn, Nat.add_mul, Nat.one_mul,
      Nat.choose_succ_succ' _ 1, Nat.choose_one_right, show 1+1 = 2 by rfl]
    omega

end Orchard

#print axioms Orchard.incident_ordinary_subset
#print axioms Orchard.incident_sdiff_bounds
#print axioms Orchard.triples_sdiff_le
#print axioms Orchard.triples_union_le
