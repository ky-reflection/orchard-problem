import Orchard.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank parity for ordered projections

Lexicographic tie breaking is fixed before and after a sector. A point
changes rank parity once for each inversion incident to it. The same
identity at an intermediate slope accounts for an entire block of
simultaneous crossings without perturbing the original points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {X Y : α → ℝ} {a b : α}

def Before (X Y : α → ℝ) (a b : α) : Prop :=
  X a < X b ∨ X a = X b ∧ Y a < Y b

def rank (T : Finset α) (X Y : α → ℝ) (a : α) : ℕ :=
  (T.filter fun b => Before X Y b a).card

def Inv (X Y : α → ℝ) (a b : α) : Prop :=
  (X b - X a) * (Y b - Y a) < 0

def inversions (T : Finset α) (X Y : α → ℝ) (a : α) : Finset α :=
  T.filter fun b => Inv X Y a b

def needs (T : Finset α) (X Y : α → ℝ) : Finset α :=
  T.filter fun a => rank T X Y a % 2 ≠ rank T Y X a % 2

def tilt (X Y : α → ℝ) (s : ℝ) (a : α) : ℝ := Y a - s * X a

def gradient (X Y : α → ℝ) (a b : α) : ℝ := (Y b - Y a) / (X b - X a)

theorem Inv.symm (h : Inv X Y a b) : Inv X Y b a := by
  unfold Inv at h ⊢
  convert h using 1
  ring

theorem Inv.swap (h : Inv X Y a b) : Inv Y X a b := by
  unfold Inv at h ⊢
  rwa [mul_comm]

theorem Inv.xne (h : Inv X Y a b) : X a ≠ X b :=
  (sub_ne_zero.mp (left_ne_zero_of_mul (show (X b-X a)*(Y b-Y a) < 0 from h).ne)).symm

theorem Inv.yne (h : Inv X Y a b) : Y a ≠ Y b := h.swap.xne

theorem Inv.ne (h : Inv X Y a b) : a ≠ b := fun e => h.xne (e ▸ rfl)

theorem before_xor (X Y : α → ℝ) (a b : α) :
    Inv X Y a b ↔ (Before X Y b a ∧ ¬ Before Y X b a) ∨
      (Before Y X b a ∧ ¬ Before X Y b a) := by
  simp only [Inv,mul_neg_iff,sub_neg,sub_pos,Before]
  grind

theorem rank_sum (T : Finset α) (X Y : α → ℝ) (a : α) :
    rank T X Y a + rank T Y X a =
      (inversions T X Y a).card +
      2 * (T.filter fun b => Before X Y b a ∧ Before Y X b a).card := by
  simp only [rank,inversions,card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : Before X Y b a <;> by_cases h' : Before Y X b a <;>
    simp [before_xor,h,h']

theorem rank_change (T : Finset α) (X Y : α → ℝ) (a : α) :
    (rank T X Y a + rank T Y X a) % 2 = (inversions T X Y a).card % 2 := by
  rw [rank_sum]
  omega

theorem mem_needs (ha : a ∈ T) : a ∈ needs T X Y ↔ (inversions T X Y a).card % 2 = 1 := by
  rw [needs,mem_filter,and_iff_right ha]
  have := rank_change T X Y a
  omega

theorem tilt_lower (X Y : α → ℝ) (a b : α) (s : ℝ) :
    Inv X (tilt X Y s) a b ↔ X a ≠ X b ∧ gradient X Y a b < s := by
  unfold Inv tilt gradient
  by_cases he : X a = X b
  · simp [he]
  rw [and_iff_right he]
  have hx := sub_ne_zero.mpr (Ne.symm he)
  have hsign : ((Y b-Y a)/(X b-X a) < s) ↔
      ((Y b-Y a)/(X b-X a) - s) * (X b-X a)^2 < 0 := by
    exact ⟨fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_ne_zero hx),
      fun h => sub_neg.mp (neg_of_mul_neg_left h (sq_nonneg _))⟩
  rw [hsign,sq,← mul_assoc,sub_mul (_ / _) s _,div_mul_cancel₀ _ hx]
  ring_nf

theorem rank_at (T : Finset α) (X Y : α → ℝ) (a : α) (s : ℝ) :
    (rank T X Y a + rank T (tilt X Y s) X a) % 2 =
      (T.filter fun b => X a ≠ X b ∧ gradient X Y a b < s).card % 2 := by
  have he : rank T X (tilt X Y s) a = rank T X Y a := by
    unfold rank
    congr 1
    ext b
    rw [mem_filter,mem_filter]
    by_cases e : X b = X a
    · simp [Before,tilt,e]
    simp [Before,e]
  rw [← he,rank_change]
  simp only [inversions,tilt_lower]

end Orchard.Wiring

#print axioms Orchard.Wiring.rank_change
#print axioms Orchard.Wiring.rank_at
