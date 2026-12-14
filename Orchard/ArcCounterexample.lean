import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-!
# A limitation of the two torsion tests

For the finite grid the real components matter. Even at order 75
the abstract bounds on doubling and tripling do not imply a projection
onto a cyclic group with fibres of size at most two.
-/

namespace Orchard.GridCounterexample

open Finset

abbrev Labels := ZMod 5 × ZMod 15

theorem size : Fintype.card Labels = 75 := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

private theorem fibre_le (m : ℕ) (z : Labels) :
    (univ.filter fun x : Labels => m • x = z).card ≤
      (univ.filter fun x : Labels => m • x = 0).card := by
  rcases (univ.filter fun x : Labels => m • x = z).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  apply card_le_card_of_injOn (fun x => x - y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [nsmul_sub, (mem_filter.mp hx).2, (mem_filter.mp hy).2, sub_self]⟩
  · exact fun _ _ _ _ he => sub_left_inj.mp he

set_option maxRecDepth 8192 in
theorem doubling (z : Labels) :
    (univ.filter fun x : Labels => (2 : ℕ) • x = z).card ≤ 1 :=
  (fibre_le 2 z).trans (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tripling (z : Labels) :
    (univ.filter fun x : Labels => (3 : ℕ) • x = z).card ≤ 3 :=
  (fibre_le 3 z).trans (by decide +kernel)

theorem killed (x : Labels) : (15 : ℕ) • x = 0 := by
  apply Prod.ext
  · exact (show ∀ a : ZMod 5, (15 : ℕ) • a = 0 by decide +kernel) x.1
  · exact (show ∀ a : ZMod 15, (15 : ℕ) • a = 0 by decide +kernel) x.2

/-- Every homomorphism to a finite cyclic group has a fibre of size at least five. -/
theorem large_fibre {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C] [IsAddCyclic C]
    (f : Labels →+ C) : ∃ z, 5 ≤ (univ.filter fun x : Labels => f x = z).card := by
  by_contra! hn
  let T := univ.filter fun z : C => (15 : ℕ) • z = 0
  have ht : T.card ≤ 15 := IsAddCyclic.card_nsmul_eq_zero_le (by decide)
  have hs : (univ : Finset Labels).card ≤ 4 * T.card := by
    apply card_le_mul_card_image_of_maps_to (f := f)
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, by rw [← map_nsmul, killed, map_zero]⟩
    · exact fun z _ => Nat.le_of_lt_succ (hn z)
  rw [card_univ, size] at hs
  omega

end Orchard.GridCounterexample

#print axioms Orchard.GridCounterexample.doubling
#print axioms Orchard.GridCounterexample.tripling
#print axioms Orchard.GridCounterexample.large_fibre
