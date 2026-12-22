import Orchard.CosetDeletion

/-!
# Completions on an arbitrary finite set

All ordered pairs are counted, including diagonal failures. On successful
pairs, each of the three coincidences is indexed by a tangent point and
any two coincidences force a flex. The remaining pairs have six-element
fibres over unordered triples.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s : Finset G}

/-- Ordered pairs in `s` whose completion is outside `s`. -/
def missingPairs (κ : G) (s : Finset G) : Finset (G × G) :=
  (s ×ˢ s).filter fun a => κ - (a.1 + a.2) ∉ s

@[simp] theorem mem_missingPairs {a : G × G} :
    a ∈ missingPairs κ s ↔ a.1 ∈ s ∧ a.2 ∈ s ∧ κ - (a.1 + a.2) ∉ s := by
  simp only [missingPairs, mem_filter, mem_product, and_assoc]

def tangentPoints (κ : G) (s : Finset G) : Finset G :=
  s.filter fun x => κ - (x + x) ∈ s

theorem flexes_subset_tangentPoints (κ : G) (s : Finset G) :
    flexes κ s ⊆ tangentPoints κ s := by
  intro x hx
  obtain ⟨hm, he⟩ := mem_flexes.mp hx
  exact mem_filter.mpr ⟨hm, he.symm ▸ hm⟩

/-- The set represented by a pair, of size three for a distinct completion. -/
def completionTriple (κ : G) (a : G × G) : Finset G :=
  {a.1, a.2, κ - (a.1 + a.2)}

def completionTriples (κ : G) (s : Finset G) : Finset (Finset G) :=
  (completionPairs κ s).image (completionTriple κ)

theorem completionTriple_card {a : G × G} (ha : a ∈ completionPairs κ s) :
    (completionTriple κ a).card = 3 := by
  obtain ⟨_, _, _, hxy, hzx, hzy⟩ := mem_completionPairs.mp ha
  rw [completionTriple, card_insert_of_notMem (by simp [hxy, hzx.symm]),
    card_insert_of_notMem (by simp [hzy.symm]), card_singleton]

theorem completionTriple_fiber {a : G × G} (ha : a ∈ completionPairs κ s) :
    ((completionPairs κ s).filter fun b => completionTriple κ b = completionTriple κ a) =
      (completionTriple κ a).offDiag := by
  ext ⟨u, v⟩
  rw [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨h, he⟩
    rw [← he]
    exact ⟨by simp [completionTriple], by simp [completionTriple],
      (mem_completionPairs.mp h).2.2.2.1⟩
  · rcases a with ⟨x, y⟩
    obtain ⟨hx, hy, hz, hxy, hzx, hzy⟩ := mem_completionPairs.mp ha
    simp only [completionTriple, mem_insert, mem_singleton, mem_completionPairs] at *
    have hyx : κ - (y + x) = κ - (x + y) := by rw [add_comm y x]
    have hxz : κ - (x + (κ - (x + y))) = y := by abel
    have hzx' : κ - ((κ - (x + y)) + x) = y := by abel
    have hyz : κ - (y + (κ - (x + y))) = x := by abel
    have hzy' : κ - ((κ - (x + y)) + y) = x := by abel
    rintro ⟨hu, hv, hne⟩
    constructor
    · grind
    · ext z
      simp only [mem_insert, mem_singleton]
      grind

theorem card_completionPairs_eq_six (κ : G) (s : Finset G) :
    (completionPairs κ s).card = 6 * (completionTriples κ s).card := by
  have hm : Set.MapsTo (completionTriple κ) ↑(completionPairs κ s) ↑(completionTriples κ s) :=
    fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _ ∈ completionTriples κ s, (6 : ℕ) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      rw [completionTriple_fiber ha, offDiag_card, completionTriple_card ha]
    _ = _ := by simp [Nat.mul_comm]

/-- General identity `D + 6T + 3b = m² + 2f` before dividing by six. -/
theorem card_missingPairs_identity (κ : G) (s : Finset G) :
    (missingPairs κ s).card + (completionPairs κ s).card + 3 * (tangentPoints κ s).card =
      s.card * s.card + 2 * (flexes κ s).card := by
  let P := (s ×ˢ s).filter fun a => κ - (a.1 + a.2) ∈ s
  let A := (tangentPoints κ s).image fun x => (x, x)
  let B := (tangentPoints κ s).image fun x => (x, κ - (x + x))
  let C := (tangentPoints κ s).image fun y => (κ - (y + y), y)
  let D := (flexes κ s).image fun x => (x, x)
  have mp (x y : G) : (x, y) ∈ P ↔ x ∈ s ∧ y ∈ s ∧ κ - (x + y) ∈ s := by
    simp only [P, mem_filter, mem_product, and_assoc]
  have ma (x y : G) : (x, y) ∈ A ↔ (x, y) ∈ P ∧ x = y := by
    rw [mp]
    simp only [A, tangentPoints, mem_image, mem_filter, Prod.mk.injEq]
    grind
  have mb (x y : G) : (x, y) ∈ B ↔ (x, y) ∈ P ∧ κ - (x + y) = x := by
    rw [mp]
    have he : κ - (x + x) = y ↔ κ - (x + y) = x := by
      simp [sub_eq_iff_eq_add, add_comm, add_left_comm]
    simp only [B, tangentPoints, mem_image, mem_filter, Prod.mk.injEq]
    grind
  have mc (x y : G) : (x, y) ∈ C ↔ (x, y) ∈ P ∧ κ - (x + y) = y := by
    rw [mp]
    have he : κ - (y + y) = x ↔ κ - (x + y) = y := by
      simp [sub_eq_iff_eq_add, add_left_comm]
    simp only [C, tangentPoints, mem_image, mem_filter, Prod.mk.injEq]
    grind
  have md (x y : G) : (x, y) ∈ D ↔ x = y ∧ x ∈ s ∧ κ - (x + x) = x := by
    simp only [D, mem_image, mem_flexes, Prod.mk.injEq]
    grind
  have hab : A ∩ B = D := by
    ext ⟨x, y⟩
    rw [mem_inter, ma, mb, md, mp]
    grind
  have habc : (A ∪ B) ∩ C = D := by
    ext ⟨x, y⟩
    rw [mem_inter, mem_union, ma, mb, mc, md, mp]
    grind
  have ca : A.card = (tangentPoints κ s).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have cb : B.card = (tangentPoints κ s).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have cc : C.card = (tangentPoints κ s).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have cd : D.card = (flexes κ s).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hsub : A ∪ B ∪ C ⊆ P := by
    rintro ⟨x, y⟩ h
    rw [mem_union, mem_union, ma, mb, mc] at h
    grind
  have good : P \ (A ∪ B ∪ C) = completionPairs κ s := by
    ext ⟨x, y⟩
    rw [mem_sdiff, mem_union, mem_union, ma, mb, mc, mp, mem_completionPairs]
    grind
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_sdiff_add_card_eq_card hsub
  have h₄ : P.card + (missingPairs κ s).card = s.card * s.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  rw [hab, cd, ca, cb] at h₁
  rw [habc, cd, cc] at h₂
  rw [good] at h₃
  omega

/-- In a strict violation, the number of failed completions is at most `3m-8`. -/
theorem card_missingPairs_of_violation
    (hv : 6 * formula s.card < (completionPairs κ s).card) :
    ((missingPairs κ s).card : ℤ) ≤ 3 * s.card - 8 := by
  rw [card_completionPairs_eq_six] at hv
  have hd := card_missingPairs_identity κ s
  rw [card_completionPairs_eq_six] at hd
  have hf := card_le_card (flexes_subset_tangentPoints κ s)
  have he := six_formula s.card
  split at he <;> omega

end Orchard

#print axioms Orchard.card_completionPairs_eq_six
#print axioms Orchard.card_missingPairs_identity
#print axioms Orchard.card_missingPairs_of_violation
