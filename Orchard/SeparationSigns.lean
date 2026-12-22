import Orchard.SeparationProof
import Orchard.BinaryBounds

/-!
# Real affine sign patterns for the seven-point certificate

After one of seven points has been moved to infinity, the other
six are ordered by a common coordinate. Subtracting two affine tests
cancels the shared vertical term. The difference cannot alternate in
sign twice along this order. Row and column sign changes leave the
minimum of agreement and disagreement invariant.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Separation

variable {α : Type} {L : Finset α} {X Y : ℕ → ℝ} {a b : α → ℝ} {F : α → ℕ → ℝ}

private def pack (u v w x y z : Bool) : ℕ :=
  u.toNat + 2*v.toNat + 4*w.toNat + 8*x.toNat + 16*y.toNat + 32*z.toNat

private theorem pack_spec : ∀ u v w x y z : Bool,
    let c := pack u v w x y z
    c < 64 ∧ bit c 0 = u ∧ bit c 1 = v ∧ bit c 2 = w ∧ bit c 3 = x ∧
    bit c 4 = y ∧ bit c 5 = z := by decide +kernel

def signs (F : α → ℕ → ℝ) (l : α) : ℕ :=
  pack (decide (0 < F l 0)) (decide (0 < F l 1)) (decide (0 < F l 2))
    (decide (0 < F l 3)) (decide (0 < F l 4)) (decide (0 < F l 5))

theorem signs_lt (F : α → ℕ → ℝ) (l : α) : signs F l < 64 :=
  (pack_spec _ _ _ _ _ _).1

theorem signs_bit {i : ℕ} {l : α} (hi : i < 7) (hp : F l 6 = 1) :
    bit (signs F l) i = decide (0 < F l i) := by
  have h := pack_spec (decide (0 < F l 0)) (decide (0 < F l 1)) (decide (0 < F l 2))
    (decide (0 < F l 3)) (decide (0 < F l 4)) (decide (0 < F l 5))
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  simp [bit,hp]

theorem admissible_signs
    (hx : ∀ i j, i < j → j < 6 → X i ≤ X j)
    (hf : ∀ l ∈ L, ∀ i < 6, F l i = Y i + a l * X i + b l)
    (hp : ∀ l ∈ L, F l 6 = 1) : Admissible L (signs F) := by
  intro i j k hij hjk hk
  by_cases h : ∀ l ∈ L, permit i j k false (signs F l) = true
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  push Not at h
  obtain ⟨l,hl,hu⟩ := h
  intro m hm
  by_contra hv
  simp [permit,signs_bit (i:=i) (by omega) (hp _ hl),signs_bit (i:=j) (by omega) (hp _ hl),
    signs_bit (i:=k) (by omega) (hp _ hl)] at hu
  simp [permit,signs_bit (i:=i) (by omega) (hp _ hm),signs_bit (i:=j) (by omega) (hp _ hm),
    signs_bit (i:=k) (by omega) (hp _ hm)] at hv
  have h₁ := hf _ hl i (by omega)
  have h₂ := hf _ hl j (by omega)
  have h₃ := hf _ hl k hk
  have h₄ := hf _ hm i (by omega)
  have h₅ := hf _ hm j (by omega)
  have h₆ := hf _ hm k hk
  rcases le_total (a m) (a l) with ha|ha
  · linarith only [hu,hv,h₁,h₂,h₄,h₅,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hx i j hij (by omega)))]
  linarith only [hu,hv,h₂,h₃,h₅,h₆,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hx j k hjk hk))]

private theorem sgn_mul {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    decide (0 < u*v) = (decide (0 < u) == decide (0 < v)) := by
  rcases lt_or_gt_of_ne hu with hu|hu <;> rcases lt_or_gt_of_ne hv with hv|hv
  · simp [hu.not_gt,hv.not_gt,mul_pos_of_neg_of_neg hu hv]
  · simp [hu.not_gt,hv,(mul_neg_of_neg_of_pos hu hv).not_gt]
  · simp [hu,hv.not_gt,(mul_neg_of_pos_of_neg hu hv).not_gt]
  · simp [hu,hv,mul_pos hu hv]

private theorem xor_signs : ∀ u v t x y c : Bool,
    ((x != y) != c) = ((((u == t) == x) != ((v == t) == y)) != ((u != v) != c)) := by
  decide +kernel

private theorem prop_ne (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ≠ Q) = (decide P != decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem projective_distance (P : α → ℕ → Prop) (U : ℕ → ℝ) (V : α → ℝ)
    (hx : ∀ i j, i < j → j < 6 → X i ≤ X j)
    (hf : ∀ l ∈ L, ∀ i < 6, F l i = Y i + a l * X i + b l)
    (hp : ∀ l ∈ L, F l 6 = 1) (hn : ∀ l ∈ L, ∀ i < 7, F l i ≠ 0)
    (hu : ∀ i < 7, U i ≠ 0) (hv : ∀ l ∈ L, V l ≠ 0)
    (hs : ∀ l ∈ L, ∀ i < 7, P l i ↔ 0 < U i * V l * F l i) :
    ∃ i j : ℕ, i < 7 ∧ j < 7 ∧ i ≠ j ∧
      (8 * (Binary.changes L P i j).card ≤ 3*L.card ∨
        5*L.card ≤ 8 * (Binary.changes L P i j).card) := by
  obtain ⟨i,j,hi,hj,hij,c,hc⟩ := short_distance (admissible_signs hx hf hp)
    (fun l _ => signs_lt F l)
  refine ⟨i,j,hi,hj,hij,?_⟩
  let d := ((decide (0 < U i) != decide (0 < U j)) != c)
  have h (l : α) (hl : l ∈ L) :
      charge (signs F l) i j c = if (decide (P l i ≠ P l j) != d) then 1 else 0 := by
    have ht (k : ℕ) (hk : k < 7) : decide (P l k) =
        ((decide (0 < U k) == decide (0 < V l)) == decide (0 < F l k)) := by
      rw [decide_eq_decide.mpr (hs l hl k hk),sgn_mul (mul_ne_zero (hu k hk) (hv l hl))
        (hn l hl k hk),sgn_mul (hu k hk) (hv l hl)]
    rw [charge,signs_bit hi (hp l hl),signs_bit hj (hp l hl),
      xor_signs (decide (0 < U i)) (decide (0 < U j)) (decide (0 < V l)),prop_ne,ht i hi,ht j hj]
  rw [sum_congr rfl h] at hc
  cases hd : d with
  | false =>
    left
    simpa only [Binary.changes,card_eq_sum_ones,sum_filter,hd,Bool.bne_false,
      decide_eq_true_eq] using hc
  | true =>
    have he : 8 * (L.filter fun l => ¬ P l i ≠ P l j).card ≤ 3*L.card := by
      simpa only [card_eq_sum_ones,sum_filter,hd,Bool.bne_true,Bool.not_eq_true',
        decide_eq_false_iff_not] using hc
    have := card_filter_add_card_filter_not (s:=L) (fun l => P l i ≠ P l j)
    right
    unfold Binary.changes
    omega

end Orchard.Separation

#print axioms Orchard.Separation.projective_distance
