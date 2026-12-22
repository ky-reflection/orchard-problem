import Orchard.QuarterDensity

/-!
# The quarter-size range and restoration of holes

The finite-group argument selects one coset. When at least twelve
points are inserted, the remaining inputs concern the real configuration
with all holes restored. The internal triple count, tangent count,
flexes and failures in these inequalities are fixed by the same set.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {A C : Finset G}
  {k ans : ℕ} {D : Finset (G × G)}

/-- Here `y` counts original triples using an inserted point, `q` the
ones on chords through holes, and `t` ordinary lines after restoration.
The last inequality is the required consequence of Melchior. -/
def RestoredCounts (κ : G) (A C : Finset G) (k ans : ℕ) : Prop :=
  let B := A ∩ C
  let l := k + (A \ C).card
  ∃ y q t : ℕ,
    ans ≤ (completionTriples κ B).card + y ∧
    2*y ≤ 2*q + 2*((tangentPoints κ B).card - (flexes κ B).card) + l*(l-1) ∧
    2*t + 6*y ≤ 2*C.card*(1+l) + l*(l-1) ∧ 3+q ≤ t

/-- Convert the restoration counts to a signed margin using the exact
number of missing completions, before applying any density estimate. -/
theorem RestoredCounts.restore_le (h : RestoredCounts κ A C k ans) :
    let u := ((A ∩ C).card : ℤ)
    let r := ((C \ A).card : ℤ)
    let l := (k : ℤ) + (A \ C).card
    let d := ((missingPairs κ (A ∩ C)).card : ℤ)
    let n := (A.card : ℤ) + k
    OrchardQuarter.restore u l r d ≤ 2 * (n*(n-3)+2-6*ans) := by
  let B := A ∩ C
  let L := k + (A \ C).card
  obtain ⟨y, q, t, ha, hy, ht, hm⟩ := h
  have hb := card_missingPairs_identity κ B
  rw [card_completionPairs_eq_six] at hb
  have hz := card_le_card (flexes_subset_tangentPoints κ B)
  have hp : ((L * (L-1) : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) - 1) := by
    rw [Nat.mul_sub_one, Int.ofNat_sub (Nat.le_mul_self _), Nat.cast_mul, mul_sub_one]
  have hn : (A.card : ℤ) + k = (B.card : ℤ) + L := by
    have := card_sdiff_add_card_inter A C
    unfold B L
    omega
  have hc : (C.card : ℤ) = (B.card : ℤ) + (C \ A).card := by
    have h := card_sdiff_add_card_inter C A
    rw [inter_comm] at h
    unfold B
    omega
  have hy' := Int.ofNat_le.mpr hy
  have ht' := Int.ofNat_le.mpr ht
  rw [Nat.cast_add, hp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Int.ofNat_sub hz] at hy'
  rw [Nat.cast_add, Nat.cast_add, hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_add, hc] at ht'
  dsimp only
  rw [show (k : ℤ) + (A \ C).card = L by unfold L; omega]
  apply OrchardQuarter.augmented (b := (completionTriples κ B).card)
    (z := (tangentPoints κ B).card) (f := (flexes κ B).card)
    (y := y) (q := q) (t := t) hn
  · change 6 * ((completionTriples κ B).card : ℤ) ≤
      (B.card : ℤ)*B.card - (missingPairs κ B).card - 3*(tangentPoints κ B).card + 2*(flexes κ B).card
    omega
  · omega
  · omega
  · exact_mod_cast ha
  · simpa only [Nat.cast_ofNat] using hy'
  · simpa only [Nat.cast_ofNat, Nat.cast_one, L] using ht'
  · omega

private theorem insertion_margin_le (u r k e : ℤ) (hr : 0 ≤ r) (he : 0 ≤ e) :
    OrchardQuarter.insert u (k+e) r ≤
      (2*(k+e)+r)*u - 2*(k+e)*(k+e) - r*r - 6*k*r - 36*k - 12*r - 4 := by
  rw [← sub_nonneg]
  unfold OrchardQuarter.insert
  convert Int.mul_nonneg he (show 0 ≤ 6*r+36 by omega) using 1
  ring

/-- The same coset must be used for both the arithmetic and its geometric counts. -/
theorem SmoothBudget.quarter_capacity (h : SmoothBudget κ A k D)
    (hr : OrchardQuarter.Region A.card k)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    ∃ C : Finset G, CompletionClosed κ C ∧ (A \ C).card ≤ 2 ∧
      ((k + (A \ C).card ≤ 11 ∧
        (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
          3*(k+(A \ C).card)*(k+(A \ C).card-1) < 6 * formula (A.card+k)) ∨
       (12 ≤ k + (A \ C).card ∧
         ∀ ans, RestoredCounts κ A C k ans → ans < formula (A.card+k))) := by
  obtain ⟨C, hc, he, hcase⟩ := h.quarter_margins hr
  refine ⟨C, hc, he, ?_⟩
  dsimp only at hcase
  rcases hcase with ⟨hl, hi⟩ | ⟨hl, hm⟩
  · have hp := hc.capacity_margin A k (h₂ C) (h₃ C)
    dsimp only at hp
    have ht := hi.trans_le (insertion_margin_le _ _ _ _ (by omega) (by omega))
    exact .inl ⟨by omega, by omega⟩
  · refine .inr ⟨by omega, fun ans ha => ?_⟩
    have hp := ha.restore_le
    dsimp only at hp
    have hf := six_formula (A.card+k)
    rw [Nat.cast_add] at hf
    rw [mul_sub ((A.card : ℤ) + k), mul_comm _ (3 : ℤ)] at hp
    split at hf <;> omega

theorem SmoothBudget.quarter_upper (h : SmoothBudget κ A k D)
    (hr : OrchardQuarter.Region A.card k)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3)
    (hi : ∀ C, CompletionClosed κ C → (A \ C).card ≤ 2 → k + (A \ C).card ≤ 11 →
      6*ans ≤ (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
        3*(k+(A \ C).card)*(k+(A \ C).card-1))
    (ha : ∀ C, CompletionClosed κ C → (A \ C).card ≤ 2 → 12 ≤ k + (A \ C).card →
      RestoredCounts κ A C k ans) :
    ans ≤ formula (A.card+k) := by
  obtain ⟨C, hc, he, ⟨hl, hp⟩ | ⟨hl, hp⟩⟩ := h.quarter_capacity hr h₂ h₃
  · have := hi C hc he hl
    omega
  · exact (hp ans (ha C hc he hl)).le

end Orchard

#print axioms Orchard.RestoredCounts.restore_le
#print axioms Orchard.SmoothBudget.quarter_capacity
#print axioms Orchard.SmoothBudget.quarter_upper
