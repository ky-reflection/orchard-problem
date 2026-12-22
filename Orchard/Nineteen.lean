import Orchard.Basic
import Orchard.NineteenData
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exceptional orchard at 19 points

A single real root of a monic cubic suffices. An explicit adjugate
witness proves each nonvanishing from an integer computation.
-/

noncomputable section

namespace Orchard.Nineteen

def cubic (t : ℝ) : ℝ := t^3 - t^2 - 2*t + 1

theorem exists_root : ∃ t : ℝ, cubic t = 0 := by
  have hc : Continuous cubic :=
    (((continuous_pow 3).sub (continuous_pow 2)).sub
      (continuous_const.mul continuous_id)).add continuous_const
  have hv : 0 ∈ Set.Icc (cubic (-2)) (cubic (-1)) := by
    norm_num [Set.mem_Icc, cubic]
  obtain ⟨t, _, ht⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hc.continuousOn hv
  exact ⟨t, ht⟩

namespace Coeff

def eval (x : Coeff) (t : ℝ) : ℝ := x.a + x.b*t + x.c*t^2

theorem eval_sub (x y : Coeff) (t : ℝ) :
    (x.sub y).eval t = x.eval t - y.eval t := by
  simp only [sub, eval, Int.cast_sub]
  ring

theorem eval_mul {t : ℝ} (ht : cubic t = 0) (x y : Coeff) :
    (x.mul y).eval t = x.eval t * y.eval t := by
  calc
    (x.mul y).eval t = x.eval t * y.eval t -
        ((x.b : ℝ)*y.c + (x.c : ℝ)*y.b + (x.c : ℝ)*y.c*(t + 1)) * cubic t := by
      simp only [mul, eval, cubic, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
    _ = _ := by rw [ht, mul_zero, sub_zero]

theorem mul_adj (x : Coeff) : x.mul x.adj = ⟨x.norm, 0, 0⟩ := by
  simp only [mul, adj, norm, Coeff.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem eval_ne_zero {t : ℝ} (ht : cubic t = 0) {x : Coeff} (hx : x.norm ≠ 0) :
    x.eval t ≠ 0 := by
  intro h
  have he := eval_mul ht x x.adj
  rw [mul_adj, h, zero_mul] at he
  apply hx
  simpa [eval] using he

end Coeff

def point (t : ℝ) (i : Fin 19) : Point :=
  ((coords i).1.eval t, (coords i).2.eval t)

/-- The complete incidence test holds also for repeated labels. -/
theorem collinear_iff {t : ℝ} (ht : cubic t = 0) (i j k : Fin 19) :
    Collinear (point t i) (point t j) (point t k) ↔ marked i j k = true := by
  have he : Collinear (point t i) (point t j) (point t k) ↔ (area i j k).eval t = 0 := by
    simp only [Collinear, point, area, Coeff.eval_sub, Coeff.eval_mul ht, sub_eq_zero]
  rw [he]
  have cert := area_checked i j k
  split at cert
  · rename_i h
    simp [h, cert, Coeff.zero, Coeff.eval]
  · rename_i h
    exact iff_of_false (Coeff.eval_ne_zero ht cert) h

theorem injective {t : ℝ} (ht : cubic t = 0) : Function.Injective (point t) := by
  intro i j h
  by_contra hij
  obtain ⟨k, hk⟩ := separated i j hij
  have hcol : Collinear (point t i) (point t j) (point t k) := by
    rw [h]
    simp [Collinear]
  have hm := (collinear_iff ht i j k).mp hcol
  simp [hk] at hm

theorem exists_configuration : ∃ f : Fin 19 → Point, Function.Injective f ∧
    ∀ i j k, Collinear (f i) (f j) (f k) ↔ marked i j k = true := by
  obtain ⟨t, ht⟩ := exists_root
  exact ⟨point t, injective ht, collinear_iff ht⟩

set_option maxHeartbeats 5000000 in
/-- The 312 ordered pairs each have exactly three labels on their line. -/
theorem counted :
    (Finset.univ.offDiag.filter fun ij : Fin 19 × Fin 19 =>
      (Finset.univ.filter fun k => marked ij.1 ij.2 k = true).card = 3).card = 312 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
/-- No pair of distinct labels admits four collinear labels. -/
theorem at_most_three : ∀ i j : Fin 19, i ≠ j →
    (Finset.univ.filter fun k => marked i j k = true).card ≤ 3 := by
  decide +kernel

#print axioms area_checked
#print axioms exists_configuration
#print axioms counted
#print axioms at_most_three

end Orchard.Nineteen
