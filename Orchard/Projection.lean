import Orchard.Lines
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Separating projections and residuals of real lines

After a common shear the horizontal coordinates of all originals are
distinct. Thus every determined line has finite slope in the same
chart. The residual is the signed vertical distance to the line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Projection

def coord (u : ℝ) (p : Point) := p.1 + u*p.2

def slope (u : ℝ) (p q : Point) := (q.2 - p.2) / (coord u q - coord u p)

def residual (u : ℝ) (p q r : Point) := (r.2 - p.2) - slope u p q * (coord u r - coord u p)

theorem separating (S : Finset Point) : ∃ u : ℝ, Set.InjOn (coord u) ↑S := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨u, hu⟩ := (Set.finite_range fun z : (↥S × ↥S) =>
    (z.2.val.1 - z.1.val.1) / (z.1.val.2 - z.2.val.2)).exists_notMem
  refine ⟨u, ?_⟩
  intro p hp q hq he
  unfold coord at he
  by_cases h : p.2 = q.2
  · rw [h] at he
    exact Prod.ext (add_right_cancel he) h
  exact (hu ⟨(⟨p,hp⟩,⟨q,hq⟩), (div_eq_iff (sub_ne_zero.mpr h)).mpr
    (by linear_combination -he)⟩).elim

variable {u : ℝ} {a b p q E : Point}

theorem slope_mul (h : coord u p ≠ coord u q) :
    slope u p q * (coord u q - coord u p) = q.2 - p.2 :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

theorem residual_mul (h : coord u p ≠ coord u q) (r : Point) :
    (coord u q - coord u p) * residual u p q r =
      (coord u q - coord u p) * (r.2 - p.2) - (q.2 - p.2) * (coord u r - coord u p) := by
  unfold residual
  rw [mul_sub, ← mul_assoc, mul_comm _ (slope u p q), slope_mul h]

theorem residual_iff (h : coord u p ≠ coord u q) (r : Point) :
    residual u p q r = 0 ↔ r ∈ line p q := by
  have hn := sub_ne_zero.mpr h.symm
  rw [← mul_eq_zero_iff_left hn, residual_mul h, mem_line, Collinear, ← sub_eq_zero (a := (q.1 - p.1) * (r.2 - p.2))]
  unfold coord
  ring_nf

theorem residual_transfer (h : coord u p ≠ coord u E) (hp : residual u a b p = 0)
    (hq : residual u a b q = 0) :
    (coord u E - coord u p) * residual u p E q =
      -(coord u q - coord u p) * residual u a b E := by
  rw [residual_mul h]
  unfold residual at *
  linear_combination (coord u E - coord u p) * hq + (coord u q - coord u E) * hp

theorem shorter (h : coord u p ≠ coord u E) (hp : residual u a b p = 0)
    (hq : residual u a b q = 0) (hne : coord u p ≠ coord u q)
    (hE : residual u a b E ≠ 0)
    (hlt : |coord u q - coord u p| < |coord u E - coord u p|) :
    0 < |residual u p E q| ∧ |residual u p E q| < |residual u a b E| := by
  have he := congrArg (fun x : ℝ => |x|) (residual_transfer h hp hq)
  simp only [abs_mul, abs_neg] at he
  have hpos := abs_pos.mpr hE
  have hleft := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  have hright := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  constructor
  · apply pos_of_mul_pos_right _ hleft.le
    rw [he]
    exact mul_pos hright hpos
  · apply lt_of_mul_lt_mul_left _ hleft.le
    rw [he]
    exact mul_lt_mul_of_pos_right hlt hpos

end Orchard.Projection

#print axioms Orchard.Projection.separating
#print axioms Orchard.Projection.shorter
