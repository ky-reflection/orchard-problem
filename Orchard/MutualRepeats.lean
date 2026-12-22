import Orchard.MutualTuran
import Mathlib.Tactic.Linarith

/-!
# Distinct pairs from a list of occurrences

Apply Turán to pivots with one occurrence. A pivot with
more occurrences costs at least twice and can be given every
possible incident pair in the upper bound.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Mutual

variable {α β : Type*} {L : Finset α} {χ : α → ℤ} {R : α → α → Prop}

def singles (L : Finset α) (user : α → β) : Finset β :=
  (L.image user).filter fun x => (L.filter fun u => user u = x).card ≤ 1

theorem singles_cost (L : Finset α) (user : α → β) :
    2*(L.image user).card ≤ L.card+(singles L user).card := by
  rw [card_eq_sum_card_image user L,singles,card_filter,← sum_add_distrib,
    mul_comm,← sum_const_nat (s := L.image user) (f := fun _ => 2) (fun _ _ => rfl)]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have ht : 0 < (L.filter fun v => user v = user u).card :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  split <;> omega

theorem singles_charge {e m v t z : ℕ}
    (he : e+t*t ≤ v*v+z) (hz : 3*z ≤ 2*t*t) (hm : 2*v ≤ m+t) :
    3*e ≤ 2*v*m := by
  have hu := Int.ofNat_le.mpr (Nat.mul_le_mul_left v hm)
  have ha := Int.ofNat_le.mpr he
  have hb := Int.ofNat_le.mpr hz
  apply Int.ofNat_le.mp
  push_cast at ha hb hu ⊢
  linarith only [ha,hb,hu,sq_nonneg ((v:ℤ)-t)]

theorem Rules.single_block (h : Rules L χ R) (user : α → β) (E : Finset (β × β))
    (he : ∀ z ∈ E, ∃ u ∈ L, ∃ v ∈ L, user u = z.1 ∧ user v = z.2 ∧ R u v) :
    let X := singles L user
    3*(E ∩ (X ×ˢ X)).card ≤ 2*X.card*X.card := by
  let X := singles L user
  let K := L.filter fun u => user u ∈ X
  have hk : K.card ≤ X.card := by
    refine card_le_card_of_injOn user (fun _ hu => (mem_filter.mp hu).2) ?_
    intro a ha b hb hab
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    have hh := (mem_filter.mp ha').2
    exact card_le_one_iff.mp hh (mem_filter.mpr ⟨ha,rfl⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hb).1,hab.symm⟩)
  refine le_trans (h.turan (show K ⊆ L from filter_subset _ _) user _ ?_)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨u,hu,v,hv,hu',hv',hr⟩ := he z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz'
  exact ⟨u,mem_filter.mpr ⟨hu,hu'.symm ▸ hx⟩,v,mem_filter.mpr ⟨hv,hv'.symm ▸ hy⟩,
    hu',hv',hr⟩

theorem Rules.count (h : Rules L χ R) (W : Finset β) (user : α → β)
    (E : Finset (β × β)) (hw : ∀ u ∈ L, user u ∈ W)
    (he : ∀ z ∈ E, ∃ u ∈ L, ∃ v ∈ L, user u = z.1 ∧ user v = z.2 ∧ R u v) :
    3*E.card ≤ 2*W.card*L.card := by
  let V := L.image user
  let X := singles L user
  have hv : V ⊆ W := image_subset_iff.mpr hw
  have hx : X ⊆ V := filter_subset _ _
  have hp : E ⊆ V ×ˢ V := by
    intro z hz
    obtain ⟨u,hu,v,hv,hu',hv',_⟩ := he z hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨u,hu,hu'⟩,mem_image.mpr ⟨v,hv,hv'⟩⟩
  have ha := card_le_card (union_subset hp (product_subset_product hx hx))
  have hb := card_union_add_card_inter E (X ×ˢ X)
  rw [card_product] at ha hb
  have hu : 3*(E ∩ (X ×ˢ X)).card ≤ 2*X.card*X.card := h.single_block user E he
  have hs : 2*V.card ≤ L.card+X.card := singles_cost L user
  exact (singles_charge (by omega) hu hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card hv)))

end Orchard.Mutual

#print axioms Orchard.Mutual.singles_charge
#print axioms Orchard.Mutual.Rules.single_block
#print axioms Orchard.Mutual.Rules.count
