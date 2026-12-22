import Orchard.RealAdapters
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Ordered pairs with a distinct cyclic completion

For a finite abelian group with a fixed collinear sum, the three
coincidence conditions meet on the same diagonal. The resulting count
also applies to a closed coset after choosing an origin.
-/

namespace Orchard

open Finset

/-- Count the ordered pairs admitting a third, distinct group element
with the prescribed sum. The correction counts the flexes. -/
theorem card_completion_pairs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (κ : G) :
    ((univ : Finset (G × G)).filter fun x =>
      x.1 ≠ x.2 ∧ κ - (x.1 + x.2) ≠ x.1 ∧ κ - (x.1 + x.2) ≠ x.2).card +
      3 * Fintype.card G =
    Fintype.card G * Fintype.card G +
      2 * ((univ : Finset G).filter fun x => κ - (x + x) = x).card := by
  let A := univ.image fun x : G => (x, x)
  let B := univ.image fun x : G => (x, κ - (x + x))
  let C := univ.image fun y : G => (κ - (y + y), y)
  let F := (univ : Finset G).filter fun x => κ - (x + x) = x
  let D := F.image fun x => (x, x)
  have ma (x y : G) : (x, y) ∈ A ↔ x = y := by simp [A]
  have mb (x y : G) : (x, y) ∈ B ↔ κ - (x + y) = x := by
    simp [B, sub_eq_iff_eq_add, add_comm, add_left_comm]
  have mc (x y : G) : (x, y) ∈ C ↔ κ - (x + y) = y := by
    simp [C, sub_eq_iff_eq_add, add_left_comm]
  have md (x y : G) : (x, y) ∈ D ↔ x = y ∧ κ - (x + x) = x := by
    simp [D, F, and_comm, and_assoc]
  have hab : A ∩ B = D := by
    ext ⟨x, y⟩
    rw [mem_inter, ma, mb, md]
    grind
  have habc : (A ∪ B) ∩ C = D := by
    ext ⟨x, y⟩
    rw [mem_inter, mem_union, ma, mb, mc, md]
    grind
  have ca : A.card = Fintype.card G :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have cb : B.card = Fintype.card G :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have cc : C.card = Fintype.card G :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have cd : D.card = F.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have good : univ \ (A ∪ B ∪ C) = (univ : Finset (G × G)).filter fun x =>
      x.1 ≠ x.2 ∧ κ - (x.1 + x.2) ≠ x.1 ∧ κ - (x.1 + x.2) ≠ x.2 := by
    ext ⟨x, y⟩
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_union, ma, mb, mc,
      not_or, and_assoc, ne_eq]
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_sdiff_add_card_eq_card (subset_univ (A ∪ B ∪ C))
  rw [hab, cd, ca, cb] at h₁
  rw [habc, cd, cc] at h₂
  rw [good, card_univ, Fintype.card_prod] at h₃
  unfold F at h₁ h₂
  omega

/-- Ordered pairs whose zero-sum completion gives three distinct residues. -/
noncomputable def cyclicPairs (n : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) :=
  univ.filter fun x => x.1 ≠ x.2 ∧ -(x.1 + x.2) ≠ x.1 ∧ -(x.1 + x.2) ≠ x.2

@[simp] theorem mem_cyclicPairs {n : ℕ} [NeZero n] {x : ZMod n × ZMod n} :
    x ∈ cyclicPairs n ↔
      x.1 ≠ x.2 ∧ -(x.1 + x.2) ≠ x.1 ∧ -(x.1 + x.2) ≠ x.2 := by
  simp only [cyclicPairs, mem_filter, mem_univ, true_and]

/-- A least nonnegative representative has triple strictly below 3n. -/
theorem cyclic_flex_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    -(x + x) = x ↔ x.val = 0 ∨ 3 * x.val = n ∨ 3 * x.val = 2 * n := by
  have h : -(x + x) = x ↔ n ∣ x.val + x.val + x.val := by
    rw [neg_eq_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
      Nat.cast_add, ZMod.natCast_zmod_val]
  rw [h]
  constructor
  · rintro ⟨t, ht⟩
    have hx := x.val_lt
    have hlt : t < 3 := by
      by_contra hge
      have := Nat.mul_le_mul_left n (show 3 ≤ t by omega)
      omega
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> omega
  · rintro (h₀ | h₁ | h₂)
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

theorem card_cyclic_flexes (n : ℕ) [NeZero n] :
    ((univ : Finset (ZMod n)).filter fun x => -(x + x) = x).card =
      if (n : ℤ) % 3 = 0 then 3 else 1 := by
  have hn := NeZero.ne n
  split
  · let b : ZMod n := ↑(n / 3)
    let c : ZMod n := ↑(2 * (n / 3))
    have hb : b.val = n / 3 := ZMod.val_natCast_of_lt (by omega)
    have hc : c.val = 2 * (n / 3) := ZMod.val_natCast_of_lt (by omega)
    have hbc : b ≠ c := by
      rw [ne_eq, ← (ZMod.val_injective n).eq_iff, hb, hc]
      omega
    have hb0 : b ≠ 0 := by rw [ne_eq, ← ZMod.val_eq_zero, hb]; omega
    have hc0 : c ≠ 0 := by rw [ne_eq, ← ZMod.val_eq_zero, hc]; omega
    have he : (univ : Finset (ZMod n)).filter (fun x => -(x + x) = x) = {b, c, 0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, cyclic_flex_iff, mem_insert, mem_singleton]
      simp only [← (ZMod.val_injective n).eq_iff, hb, hc, ZMod.val_zero]
      omega
    rw [he, card_insert_of_notMem (by simp [hbc, hb0]),
      card_insert_of_notMem (by simp [hc0]), card_singleton]
  · have he : (univ : Finset (ZMod n)).filter (fun x => -(x + x) = x) = {0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, cyclic_flex_iff, mem_singleton]
      rw [← ZMod.val_eq_zero]
      omega
    rw [he, card_singleton]

/-- Each unordered triple has six ordered pairs. This count is valid
even for n = 1 or 2, when there are no triples. -/
theorem card_cyclicPairs (n : ℕ) [NeZero n] :
    (cyclicPairs n).card = 6 * formula n := by
  have h : (cyclicPairs n).card + 3 * n = n * n +
      2 * ((univ : Finset (ZMod n)).filter fun x => -(x + x) = x).card := by
    simpa only [cyclicPairs, ZMod.card, zero_sub] using card_completion_pairs (0 : ZMod n)
  rw [card_cyclic_flexes] at h
  have hc := six_formula n
  split at h <;> split at hc <;> omega

end Orchard

#print axioms Orchard.card_completion_pairs
#print axioms Orchard.cyclic_flex_iff
#print axioms Orchard.card_cyclic_flexes
#print axioms Orchard.card_cyclicPairs
