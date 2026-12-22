import Orchard.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A binary distance bound

Each coordinate separates at most half of the square of the number
of words, counting ordered pairs. Averaging finds a pair of different
indices with small Hamming distance. Repeated words are allowed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Binary

variable {α β : Type}

def changes (L : Finset β) (P : β → α → Prop) (x y : α) :=
  L.filter fun l => P l x ≠ P l y

theorem coordinate (I : Finset α) (P : α → Prop) :
    (I.offDiag.filter fun z => P z.1 ≠ P z.2).card ≤ I.card * I.card / 2 := by
  let A := I.filter P
  let B := I.filter fun x => ¬ P x
  have hs : (I.offDiag.filter fun z => P z.1 ≠ P z.2) ⊆ A ×ˢ B ∪ B ×ˢ A := by
    intro z hz
    simp only [mem_filter,mem_offDiag] at hz
    simp only [A,B,mem_union,mem_product,mem_filter]
    by_cases h : P z.1
    · exact Or.inl ⟨⟨hz.1.1,h⟩,hz.1.2.1,fun h' => hz.2 (propext (iff_of_true h h'))⟩
    exact Or.inr ⟨⟨hz.1.1,h⟩,hz.1.2.1,Classical.byContradiction fun h' =>
      hz.2 (propext (iff_of_false h h'))⟩
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_product,card_product] at ht
  apply ht.trans
  have he : A.card + B.card = I.card := card_filter_add_card_filter_not P
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),← he]
  rcases le_total A.card B.card with h|h <;> nlinarith [Nat.mul_le_mul h h]

theorem total (I : Finset α) (L : Finset β) (P : β → α → Prop) :
    (∑ z ∈ I.offDiag, (changes L P z.1 z.2).card) ≤ L.card * (I.card * I.card / 2) := by
  have he : (∑ z ∈ I.offDiag, (changes L P z.1 z.2).card) =
      ∑ l ∈ L, (I.offDiag.filter fun z => P l z.1 ≠ P l z.2).card := by
    simp only [changes,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [he]
  have h := sum_le_sum (s := L) (fun l _ => coordinate I (P l))
  rw [sum_const,nsmul_eq_mul] at h
  exact h

theorem short_pair (I : Finset α) (L : Finset β) (P : β → α → Prop) (hi : 1 < I.card) :
    ∃ p ∈ I, ∃ q ∈ I, p ≠ q ∧
      I.card * (I.card-1) * (changes L P p q).card ≤ L.card * (I.card*I.card/2) := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hi
  have hn : I.offDiag.Nonempty := ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,hne⟩⟩
  obtain ⟨⟨x,y⟩,hz,hmin⟩ := I.offDiag.exists_min_image
    (fun z => (changes L P z.1 z.2).card) hn
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hz
  refine ⟨x,hx,y,hy,hxy,?_⟩
  have h := (sum_le_sum hmin).trans (total I L P)
  rw [sum_const,nsmul_eq_mul,offDiag_card,← Nat.mul_sub_one] at h
  exact h

end Orchard.Binary

#print axioms Orchard.Binary.short_pair
