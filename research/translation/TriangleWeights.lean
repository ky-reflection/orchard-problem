import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pure finite weighted-triangle and bounded-multiplicity inequalities in `ℕ`. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.Grid

/-- Pure `ℕ` Cauchy–Schwarz variant: if `a p ^ 2 ≤ b p * c p` on `S`, then
`(∑ p ∈ S, a p) ^ 2 ≤ (∑ p ∈ S, b p) * (∑ p ∈ S, c p)`. -/
theorem sum_sq_le_mul_sum_of_sq_le_mul {α : Type*} (S : Finset α) (a b c : α → ℕ)
    (h : ∀ p ∈ S, a p ^ 2 ≤ b p * c p) :
    (∑ p ∈ S, a p) ^ 2 ≤ (∑ p ∈ S, b p) * (∑ p ∈ S, c p) := by
  have hpair : ∀ p ∈ S, ∀ q ∈ S, 2 * (a p * a q) ≤ b p * c q + b q * c p := by
    intro p hp q hq
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have h4 : 4 * (b p * c q) * (b q * c p) ≤ (b p * c q + b q * c p) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((b p * c q : ℤ) - (b q * c p : ℤ))]
    calc
      (2 * (a p * a q)) ^ 2 = 4 * a p ^ 2 * a q ^ 2 := by ring
      _ ≤ 4 * (b p * c p) * (b q * c q) := by
        have h1 := Nat.mul_le_mul_left 4 (h p hp)
        exact Nat.mul_le_mul h1 (h q hq)
      _ = 4 * (b p * c q) * (b q * c p) := by ring
      _ ≤ (b p * c q + b q * c p) ^ 2 := h4
  have hsum :
      2 * (∑ p ∈ S, a p) ^ 2 ≤ 2 * ((∑ p ∈ S, b p) * (∑ p ∈ S, c p)) := by
    calc
      2 * (∑ p ∈ S, a p) ^ 2
          = 2 * ((∑ p ∈ S, a p) * (∑ q ∈ S, a q)) := by rw [sq]
      _ = ∑ p ∈ S, ∑ q ∈ S, 2 * (a p * a q) := by
            rw [sum_mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, (b p * c q + b q * c p) :=
            sum_le_sum fun p hp => sum_le_sum fun q hq => hpair p hp q hq
      _ = (∑ p ∈ S, ∑ q ∈ S, b p * c q) + (∑ p ∈ S, ∑ q ∈ S, b q * c p) := by
            simp only [sum_add_distrib]
      _ = (∑ p ∈ S, b p) * (∑ q ∈ S, c q) + (∑ q ∈ S, b q) * (∑ p ∈ S, c p) := by
            congr 1
            · rw [sum_mul_sum]
            · rw [sum_comm, sum_mul_sum]
      _ = 2 * ((∑ p ∈ S, b p) * (∑ p ∈ S, c p)) := by ring
  exact Nat.le_of_mul_le_mul_left hsum (by decide : 0 < 2)

/-- Weighted-triangle Cauchy–Schwarz inequality in pure `ℕ`. -/
theorem weighted_triangle_sq {ι : Type*} (I : Finset ι) (w : ι → ι → ℕ) (N : ι → ι → ι → ℕ)
    (h1 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w i j * w j k)
    (h2 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w i j * w k i) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, N i j k) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ I, w i j ^ 2) * (∑ i ∈ I, ∑ j ∈ I, w i j) ^ 2 := by
  have hcell : ∀ p ∈ I ×ˢ I,
      (∑ k ∈ I, N p.1 p.2 k) ^ 2 ≤
        w p.1 p.2 ^ 2 * ((∑ k ∈ I, w p.2 k) * (∑ l ∈ I, w l p.1)) := by
    intro p hp
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    calc
      (∑ k ∈ I, N p.1 p.2 k) ^ 2
          = (∑ k ∈ I, N p.1 p.2 k) * (∑ l ∈ I, N p.1 p.2 l) := by rw [sq]
      _ = ∑ k ∈ I, ∑ l ∈ I, N p.1 p.2 k * N p.1 p.2 l := by rw [sum_mul_sum]
      _ ≤ ∑ k ∈ I, ∑ l ∈ I, (w p.1 p.2 * w p.2 k) * (w p.1 p.2 * w l p.1) :=
            sum_le_sum fun k hk => sum_le_sum fun l hl =>
              Nat.mul_le_mul (h1 p.1 hi p.2 hj k hk) (h2 p.1 hi p.2 hj l hl)
      _ = ∑ k ∈ I, ∑ l ∈ I, w p.1 p.2 ^ 2 * (w p.2 k * w l p.1) := by
            refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
            ring
      _ = w p.1 p.2 ^ 2 * (∑ k ∈ I, ∑ l ∈ I, w p.2 k * w l p.1) := by
            simp only [← mul_sum]
      _ = w p.1 p.2 ^ 2 * ((∑ k ∈ I, w p.2 k) * (∑ l ∈ I, w l p.1)) := by
            rw [sum_mul_sum]
  have hcs := sum_sq_le_mul_sum_of_sq_le_mul (I ×ˢ I)
    (fun p => ∑ k ∈ I, N p.1 p.2 k)
    (fun p => w p.1 p.2 ^ 2)
    (fun p => (∑ k ∈ I, w p.2 k) * (∑ l ∈ I, w l p.1))
    hcell
  have hsum_c :
      (∑ p ∈ I ×ˢ I, (∑ k ∈ I, w p.2 k) * (∑ l ∈ I, w l p.1)) =
        (∑ i ∈ I, ∑ j ∈ I, w i j) ^ 2 := by
    rw [sum_product]
    calc
      ∑ i ∈ I, ∑ j ∈ I, (∑ k ∈ I, w j k) * (∑ l ∈ I, w l i)
          = ∑ i ∈ I, ∑ j ∈ I, (∑ l ∈ I, w l i) * (∑ k ∈ I, w j k) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
      _ = (∑ i ∈ I, ∑ l ∈ I, w l i) * (∑ j ∈ I, ∑ k ∈ I, w j k) := by
              rw [sum_mul_sum]
      _ = (∑ l ∈ I, ∑ i ∈ I, w l i) * (∑ j ∈ I, ∑ k ∈ I, w j k) := by
              rw [sum_comm]
      _ = (∑ i ∈ I, ∑ j ∈ I, w i j) ^ 2 := by rw [sq]
  simpa only [sum_product, hsum_c] using hcs

/-- Thresholded weighted-triangle inequality in pure `ℕ`:
if every positive `N i j k` has all three edge weights `≥ t`, then
`t ^ 2 * (∑ N) ^ 2 ≤ (∑ w ^ 2) ^ 3`. -/
theorem weighted_triangle_threshold {ι : Type*} (I : Finset ι) (w : ι → ι → ℕ)
    (N : ι → ι → ι → ℕ) (t : ℕ)
    (h1 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w i j * w j k)
    (h2 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w i j * w k i)
    (ht : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, 0 < N i j k →
      t ≤ w i j ∧ t ≤ w j k ∧ t ≤ w k i) :
    t ^ 2 * (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, N i j k) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ I, w i j ^ 2) ^ 3 := by
  let w' : ι → ι → ℕ := fun i j => if t ≤ w i j then w i j else 0
  have h1' : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w' i j * w' j k := by
    intro i hi j hj k hk
    rcases Nat.eq_zero_or_pos (N i j k) with hz | hpos
    · simp [hz]
    · obtain ⟨hij, hjk, _⟩ := ht i hi j hj k hk hpos
      simpa [w', hij, hjk] using h1 i hi j hj k hk
  have h2' : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, N i j k ≤ w' i j * w' k i := by
    intro i hi j hj k hk
    rcases Nat.eq_zero_or_pos (N i j k) with hz | hpos
    · simp [hz]
    · obtain ⟨hij, _, hki⟩ := ht i hi j hj k hk hpos
      simpa [w', hij, hki] using h2 i hi j hj k hk
  have hbase := weighted_triangle_sq I w' N h1' h2'
  have hsq_le :
      (∑ i ∈ I, ∑ j ∈ I, w' i j ^ 2) ≤ ∑ i ∈ I, ∑ j ∈ I, w i j ^ 2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    dsimp [w']
    split_ifs <;> simp
  have hlin_le :
      t * (∑ i ∈ I, ∑ j ∈ I, w' i j) ≤ ∑ i ∈ I, ∑ j ∈ I, w' i j ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp [w']
    split_ifs with h
    · rw [sq]
      exact Nat.mul_le_mul_right _ h
    · simp
  have hlin : t * (∑ i ∈ I, ∑ j ∈ I, w' i j) ≤ ∑ i ∈ I, ∑ j ∈ I, w i j ^ 2 :=
    hlin_le.trans hsq_le
  calc
    t ^ 2 * (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, N i j k) ^ 2
        ≤ t ^ 2 * ((∑ i ∈ I, ∑ j ∈ I, w' i j ^ 2) * (∑ i ∈ I, ∑ j ∈ I, w' i j) ^ 2) :=
          Nat.mul_le_mul_left _ hbase
    _ = (∑ i ∈ I, ∑ j ∈ I, w' i j ^ 2) * (t * ∑ i ∈ I, ∑ j ∈ I, w' i j) ^ 2 := by ring
    _ ≤ (∑ i ∈ I, ∑ j ∈ I, w i j ^ 2) * (∑ i ∈ I, ∑ j ∈ I, w i j ^ 2) ^ 2 :=
          Nat.mul_le_mul hsq_le (Nat.pow_le_pow_left hlin 2)
    _ = (∑ i ∈ I, ∑ j ∈ I, w i j ^ 2) ^ 3 := by ring

/-- Bounded pointwise multiplicity gives a linear cardinality sum bound. -/
theorem bounded_mult_sum {α β : Type*} (L : Finset α) (E : Finset β) (P : β → Finset α) (μ : ℕ)
    (hsub : ∀ e ∈ E, P e ⊆ L)
    (hmult : ∀ x ∈ L, (E.filter fun e => x ∈ P e).card ≤ μ) :
    ∑ e ∈ E, (P e).card ≤ μ * L.card := by
  have heq : ∑ e ∈ E, (P e).card = ∑ x ∈ L, (E.filter fun e => x ∈ P e).card := by
    calc
      ∑ e ∈ E, (P e).card
          = ∑ e ∈ E, ∑ x ∈ L, if x ∈ P e then 1 else 0 := by
              refine sum_congr rfl fun e he => ?_
              rw [sum_boole, Nat.cast_id]
              congr 1
              ext x
              simp only [mem_filter]
              exact (and_iff_right_of_imp (fun hx => hsub e he hx)).symm
      _ = ∑ x ∈ L, ∑ e ∈ E, if x ∈ P e then 1 else 0 := sum_comm
      _ = ∑ x ∈ L, (E.filter fun e => x ∈ P e).card := by
            refine sum_congr rfl fun x _ => ?_
            simp [sum_boole]
  rw [heq]
  calc
    ∑ x ∈ L, (E.filter fun e => x ∈ P e).card
        ≤ ∑ _x ∈ L, μ := sum_le_sum fun x hx => hmult x hx
    _ = L.card * μ := by simp
    _ = μ * L.card := mul_comm _ _

/-- Bounded pointwise multiplicity gives both linear and quadratic cardinality sum bounds. -/
theorem bounded_mult_sq_sum {α β : Type*} (L : Finset α) (E : Finset β) (P : β → Finset α) (μ : ℕ)
    (hsub : ∀ e ∈ E, P e ⊆ L)
    (hmult : ∀ x ∈ L, (E.filter fun e => x ∈ P e).card ≤ μ) :
    (∑ e ∈ E, (P e).card ≤ μ * L.card) ∧ (∑ e ∈ E, (P e).card ^ 2 ≤ μ * L.card ^ 2) := by
  have hlin := bounded_mult_sum L E P μ hsub hmult
  refine ⟨hlin, ?_⟩
  calc
    ∑ e ∈ E, (P e).card ^ 2
        ≤ ∑ e ∈ E, (P e).card * L.card := by
          refine sum_le_sum fun e he => ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ (card_le_card (hsub e he))
    _ = (∑ e ∈ E, (P e).card) * L.card := by rw [sum_mul]
    _ ≤ (μ * L.card) * L.card := Nat.mul_le_mul_right _ hlin
    _ = μ * L.card ^ 2 := by ring

/-- Charging `L.card ^ 2` to ordered pairs `L.card * (L.card - 1)` when `5 ≤ L.card`. -/
theorem bounded_mult_line_pairs {α : Type*} (L : Finset α) (h5 : 5 ≤ L.card) :
    4 * L.card ^ 2 ≤ 5 * (L.card * (L.card - 1)) := by
  have h1 : 1 ≤ L.card := by omega
  zify [h1]
  nlinarith

/-- Charging `L.card ^ 2` to ordered pairs `L.card * (L.card - 1)` when `2 ≤ L.card`. -/
theorem bounded_mult_line_pairs_two {α : Type*} (L : Finset α) (h2 : 2 ≤ L.card) :
    L.card ^ 2 ≤ 2 * (L.card * (L.card - 1)) := by
  have h1 : 1 ≤ L.card := by omega
  zify [h1]
  nlinarith

/-- Summed version of `bounded_mult_line_pairs_two` over a family of lines of size `≥ 2`. -/
theorem sum_sq_le_two_mul_ordered_pairs {α β : Type*} (A : Finset β) (P : β → Finset α)
    (h2 : ∀ l ∈ A, 2 ≤ (P l).card) :
    ∑ l ∈ A, (P l).card ^ 2 ≤ 2 * ∑ l ∈ A, (P l).card * ((P l).card - 1) := by
  rw [mul_sum]
  exact sum_le_sum fun l hl => bounded_mult_line_pairs_two (P l) (h2 l hl)

#print axioms sum_sq_le_mul_sum_of_sq_le_mul
#print axioms weighted_triangle_sq
#print axioms weighted_triangle_threshold
#print axioms bounded_mult_sum
#print axioms bounded_mult_sq_sum
#print axioms bounded_mult_line_pairs
#print axioms bounded_mult_line_pairs_two
#print axioms sum_sq_le_two_mul_ordered_pairs

end Orchard.Grid
