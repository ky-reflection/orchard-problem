import Orchard.SmallCoset

/-!
# Reinsertion in the small-complement range

The available capacity consists of triples on the retained coset,
six tangents and one chord per hole for each external point, and one
triple for each unordered pair of inserted points. The group argument
bounds this expression. An application to points must verify these
geometric charges for the same coset.
-/

namespace Orchard

open Finset OrchardLosses

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {A C : Finset G}
  {k : ℕ} {D : Finset (G × G)}

/-- A signed margin for any closed coset. The `k` external points incur
the tangent and chord allowance, while smooth outliers only contribute
to the pool of inserted pairs. -/
theorem CompletionClosed.capacity_margin (hc : CompletionClosed κ C) (A : Finset G) (k : ℕ)
    (h₂ : ∀ t : G, (C.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : (flexes κ C).card ≤ 3) :
    let u := ((A ∩ C).card : ℤ)
    let r := ((C \ A).card : ℤ)
    let l := (k : ℤ) + (A \ C).card
    let cost := (completionPairs κ (A ∩ C)).card +
      6*k*(6+(C \ A).card) + 3*(k+(A \ C).card)*(k+(A \ C).card-1)
    (cost : ℤ) + ((2*l+r)*u - 2*l*l - r*r - 6*k*r - 36*k - 12*r - 4) ≤
      6 * (formula (A.card+k) : ℤ) := by
  intro u r l cost
  have hu : (C.card : ℤ) = u + r := by
    have ht := card_sdiff_add_card_inter C A
    rw [inter_comm] at ht
    unfold u r
    omega
  have hn : ((A.card + k : ℕ) : ℤ) = u + l := by
    have ht := card_sdiff_add_card_inter A C
    unfold u l
    omega
  have hd := hc.card_completionPairs_deleted_le (u := A ∩ C) inter_subset_right h₂ h₃
  rw [sdiff_inter_self_right, hu] at hd
  change ((completionPairs κ (A ∩ C)).card : ℤ) ≤ (u+r)*(u+r) - 3*(u+r) + 6 - 3*r*(u-5) at hd
  have hf : (u+l)*(u+l) - 3*(u+l) + 2 ≤ 6 * (formula (A.card+k) : ℤ) := by
    rw [six_formula, hn]
    split <;> omega
  have hp (n : ℕ) : ((n * (n-1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [Nat.mul_sub_one, Int.ofNat_sub (Nat.le_mul_self _), Nat.cast_mul, mul_sub_one]
  have he : (cost : ℤ) = (completionPairs κ (A ∩ C)).card +
      6 * (k : ℤ) * (6+r) + 3 * (l*(l-1)) := by
    unfold cost l r
    rw [Nat.mul_assoc 3, Nat.cast_add, Nat.cast_mul, hp]
    push_cast
    rfl
  rw [he]
  refine le_trans ?_ hf
  calc
    _ ≤ ((u+r)*(u+r) - 3*(u+r) + 6 - 3*r*(u-5)) + 6*k*(6+r) + 3*(l*(l-1)) +
        ((2*l+r)*u - 2*l*l - r*r - 6*k*r - 36*k - 12*r - 4) :=
      add_le_add_left (add_le_add_left (add_le_add_left hd _) _) _
    _ = _ := by ring

/-- In the small-complement region there is a coset whose capacity is
strictly below the target. The proof uses the integer endpoint checks
at the actual numbers of holes and outliers. -/
theorem SmoothBudget.small_capacity_lt (h : SmoothBudget κ A k D) (hs : Small A.card k)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    ∃ C : Finset G, CompletionClosed κ C ∧
      (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
        3*(k+(A \ C).card)*(k+(A \ C).card-1) < 6 * formula (A.card+k) := by
  obtain ⟨C, hc, he, hr⟩ := h.small_coset hs
  have ha := hc.capacity_margin A k (h₂ C) (h₃ C)
  dsimp only at ha
  have hb := card_sdiff_add_card_inter A C
  obtain ⟨hm, hk, hmk⟩ := hs
  have ht := reinsert_small (A ∩ C).card k (A \ C).card (C \ A).card
    (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨C, hc, by omega⟩

theorem SmoothBudget.small_capacity (h : SmoothBudget κ A k D) (hs : Small A.card k)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    ∃ C : Finset G, CompletionClosed κ C ∧
      (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
        3*(k+(A \ C).card)*(k+(A \ C).card-1) ≤ 6 * formula (A.card+k) := by
  obtain ⟨C, hc, ht⟩ := h.small_capacity_lt hs h₂ h₃
  exact ⟨C, hc, ht.le⟩

end Orchard

#print axioms Orchard.CompletionClosed.capacity_margin
#print axioms Orchard.SmoothBudget.small_capacity_lt
#print axioms Orchard.SmoothBudget.small_capacity
