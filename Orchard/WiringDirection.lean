import Orchard.WiringFlow
import Orchard.WiringEnumeration

/-!
# Rank parity is determined by the partner on an axis

For doubled primary fibres the parity of the lexicographic rank is
the lower or upper position within the fibre. Negating the primary
coordinate does not change it. Negating the secondary one exchanges
the two positions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {X Y : α → ℝ} {a b : α}

def partnerSign (T : Finset α) (X Y : α → ℝ) (a : α) : ℤ :=
  ∑ b ∈ T.filter (fun b => X b = X a), direction Y a b

theorem Separates.swap (h : Separates T X Y) : Separates T Y X :=
  fun _ ha _ hb hy hx => h _ ha _ hb hx hy

theorem Twice.parity_fibre (hx : Twice T X) (ha : a ∈ T) (Y : α → ℝ) :
    parity T (Before X Y) a =
      (((T.filter (fun b => X b = X a)).filter fun b => Y b < Y a).card : ℤ) := by
  let B := T.filter fun b => X b = X a
  let L := T.filter fun b => X b < X a
  let H := B.filter fun b => Y b < Y a
  have hc : H.card < 2 := by
    rw [← hx a ha]
    refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
    have := (mem_filter.mp (h (mem_filter.mpr ⟨ha,rfl⟩))).2
    exact lt_irrefl _ this
  have he : T.filter (fun b => Before X Y b a) = L ∪ H := by
    ext b
    simp only [L,H,B,Before,mem_filter,mem_union]
    grind
  have hd : Disjoint L H := by
    apply disjoint_left.mpr
    intro b hb hc
    exact (mem_filter.mp hb).2.ne (mem_filter.mp (mem_filter.mp hc).1).2
  have hl : L.card % 2 = 0 := hx.below _
  rw [Wiring.parity,he,card_union_of_disjoint hd]
  change (((L.card+H.card)%2 : ℕ) : ℤ) = H.card
  omega

theorem Twice.parity_neg (hx : Twice T X) (ha : a ∈ T) (Y : α → ℝ) :
    parity T (Before (-X) Y) a = parity T (Before X Y) a := by
  rw [hx.neg.parity_fibre ha,hx.parity_fibre ha]
  simp only [Pi.neg_apply,neg_inj]

theorem Twice.sign (hx : Twice T X) (hi : Separates T X Y) (ha : a ∈ T) :
    partnerSign T X Y a = 1 - 2 * parity T (Before X Y) a := by
  let B := T.filter fun b => X b = X a
  have hc : B.card = 2 := hx _ ha
  have hm : a ∈ B := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B.erase a).card = 1 by rw [card_erase_of_mem hm,hc])
  have hba : b ∈ B.erase a := by rw [hb]; simp
  obtain ⟨hne,hb'⟩ := mem_erase.mp hba
  obtain ⟨ht,he⟩ := mem_filter.mp hb'
  have hy : Y b ≠ Y a := fun e => hne (hi _ ht _ ha he e)
  have hB : B = {a,b} := by rw [← hb,insert_erase hm]
  rw [hx.parity_fibre ha,partnerSign]
  change (∑ b ∈ B, direction Y a b) = 1-2*((B.filter fun b => Y b < Y a).card : ℤ)
  rw [hB]
  rcases lt_or_gt_of_ne hy with h|h <;>
    simp [direction,h,h.not_gt,hne.symm,filter_insert,filter_singleton]

theorem Twice.parity_other_neg (hx : Twice T X) (hi : Separates T X Y) (ha : a ∈ T) :
    parity T (Before X (-Y)) a = 1 - parity T (Before X Y) a := by
  have hn : partnerSign T X (-Y) a = -partnerSign T X Y a := by
    simp only [partnerSign,direction_neg,sum_neg_distrib]
  rw [hx.sign hi.swap.neg.swap ha,hx.sign hi ha] at hn
  omega

end Orchard.Wiring

#print axioms Orchard.Wiring.Twice.sign
#print axioms Orchard.Wiring.Twice.parity_other_neg
