import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Three colours with repeated pivots

An ordered pair needs a pair of occurrences of different colours.
The two occurrences may depend on the pair. On a pivot forced to
one colour no other choice is possible, so each of the three
monochromatic squares is disjoint from the ordered pair set.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Mutual

variable {α β : Type*} {L : Finset α} {E : Finset (β × β)}
  {user : α → β} {χ : α → ℤ} {x : β} {i j : ℤ}

def forced (L : Finset α) (user : α → β) (χ : α → ℤ) (i : ℤ) : Finset β :=
  (L.image user).filter fun x => ∀ u ∈ L, user u = x → χ u = i

theorem forced_sub (L : Finset α) (user : α → β) (χ : α → ℤ) (i : ℤ) :
    forced L user χ i ⊆ L.image user := filter_subset _ _

theorem forced_disjoint (h : i ≠ j) :
    Disjoint (forced L user χ i ×ˢ forced L user χ i)
      (forced L user χ j ×ˢ forced L user χ j) := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨hm,hi⟩ := mem_filter.mp (mem_product.mp hp).1
  obtain ⟨u,hu,he⟩ := mem_image.mp hm
  exact h ((hi u hu he).symm.trans ((mem_filter.mp (mem_product.mp hp').1).2 u hu he))

theorem cost (L : Finset α) (user : α → β) (χ : α → ℤ)
    (hc : ∀ u ∈ L, 0 ≤ χ u ∧ χ u < 3) :
    2*(L.image user).card ≤ L.card+(forced L user χ 0).card+
      (forced L user χ 1).card+(forced L user χ 2).card := by
  rw [card_eq_sum_card_image user L]
  unfold forced
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    mul_comm,← sum_const_nat (s := L.image user) (f := fun _ => 2) (fun _ _ => rfl)]
  apply sum_le_sum
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  let T := L.filter fun v => user v = user u
  have hmem : u ∈ T := mem_filter.mpr ⟨hu,rfl⟩
  change 2 ≤ T.card+_+_+_
  by_cases hm : 1 < T.card
  · omega
  have ht : 0 < T.card := card_pos.mpr ⟨u,hmem⟩
  have he (j : ℤ) (hj : χ u = j) : ∀ v ∈ L, user v = user u → χ v = j := by
    intro v hv hv'
    rw [card_le_one_iff.mp (le_of_not_gt hm) (mem_filter.mpr ⟨hv,hv'⟩) hmem]
    exact hj
  have := hc u hu
  rcases (show χ u=0 ∨ χ u=1 ∨ χ u=2 by omega) with h|h|h
  · rw [ite_eq_left (he 0 h)]
    omega
  · rw [ite_eq_left (he 1 h)]
    omega
  rw [ite_eq_left (he 2 h)]
  omega

theorem three_sizes (a b c v m e : ℕ)
    (hc : e+a*a+b*b+c*c ≤ v*v) (hu : 2*v ≤ m+a+b+c) :
    3*e ≤ 2*v*m := by
  have h := Nat.mul_le_mul_left v hu
  have ht := Int.ofNat_le.mpr h
  have he := Int.ofNat_le.mpr hc
  apply Int.ofNat_le.mp
  push_cast at ht he ⊢
  linarith only [ht,he,sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)-c),sq_nonneg ((b:ℤ)-c),
    sq_nonneg ((v:ℤ)-a-b-c)]

theorem count (W : Finset β) (L : Finset α) (E : Finset (β × β))
    (user : α → β) (χ : α → ℤ) (hw : ∀ u ∈ L, user u ∈ W)
    (hc : ∀ u ∈ L, 0 ≤ χ u ∧ χ u < 3)
    (he : ∀ p ∈ E, ∃ u ∈ L, ∃ v ∈ L, user u = p.1 ∧ user v = p.2 ∧ χ u ≠ χ v) :
    3*E.card ≤ 2*W.card*L.card := by
  let V := L.image user
  let R := forced L user χ
  have hv : V ⊆ W := image_subset_iff.mpr hw
  have hd (i : ℤ) : Disjoint E (R i ×ˢ R i) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨u,hu,v,hv,hu',hv',hne⟩ := he p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp'
    exact hne (((mem_filter.mp h₁).2 u hu hu').trans ((mem_filter.mp h₂).2 v hv hv').symm)
  have hs (i : ℤ) : R i ×ˢ R i ⊆ V ×ˢ V :=
    product_subset_product (forced_sub _ _ _ _) (forced_sub _ _ _ _)
  have hp : E ⊆ V ×ˢ V := by
    intro p h
    obtain ⟨u,hu,v,hv,hu',hv',_⟩ := he p h
    exact mem_product.mpr ⟨mem_image.mpr ⟨u,hu,hu'⟩,mem_image.mpr ⟨v,hv,hv'⟩⟩
  have h := card_le_card (union_subset (union_subset (union_subset hp (hs 0)) (hs 1)) (hs 2))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hd 2,forced_disjoint (by decide)⟩,forced_disjoint (by decide)⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨hd 1,forced_disjoint (by decide)⟩),
      card_union_of_disjoint (hd 0),card_product,card_product,card_product,card_product] at h
  exact (three_sizes _ _ _ _ _ _ h (cost L user χ hc)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card hv)))

end Orchard.Mutual

#print axioms Orchard.Mutual.three_sizes
#print axioms Orchard.Mutual.count
