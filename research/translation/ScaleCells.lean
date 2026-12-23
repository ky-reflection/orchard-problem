import research.translation.InteriorBudget
import Mathlib.Algebra.Order.Archimedean.Basic
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

variable {a b r x y : ℝ} {m Q : ℕ}

def widthFactor (Q : ℕ) := 4096*(Nat.factorial 10+1)*Q^16

private theorem small_bound (f q : ℝ) (h : 0 ≤ f) (p : 0 < q) :
    f*q < (f+1)^45*q := by
  have z : 1 ≤ f+1 := by linarith
  apply mul_lt_mul_of_pos_right _ p
  apply lt_of_lt_of_le (show f < f+1 by linarith)
  simpa using pow_le_pow_right₀ z (show 1 ≤ 45 by decide)

set_option maxRecDepth 6000 in
theorem short_scale (mq : m ≤ Q^36) (p : r > 0) (q : 0 < Q) :
    (m:ℝ)^20 * ((Nat.factorial 10 : ℝ)*((r/widthFactor Q)*(4096/r))^45) < 1 := by
  have h : (m:ℝ)^20 ≤ ((Q:ℝ)^16)^45 := by
    rw [← pow_mul, show 16*45 = 36*20 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast mq) 20
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity))
  let z : ℝ := (Nat.factorial 10:ℝ)+1
  have e : r/(widthFactor Q:ℝ)*(4096/r) = (z*(Q:ℝ)^16)⁻¹ := by
    unfold widthFactor z
    push_cast
    field_simp
  rw [e,inv_pow,← div_eq_mul_inv,← mul_div_assoc,div_lt_one (by positivity),mul_pow,mul_comm]
  have qp : (0:ℝ) < Q := Nat.cast_pos.mpr q
  have endp := small_bound (Nat.factorial 10:ℝ) _ (Nat.cast_nonneg _) (pow_pos (pow_pos qp 16) 45)
  unfold z
  exact endp

def near (a b x : ℝ) := min (x-a) (b-x)
def side (a b x : ℝ) := decide (x-a ≤ b-x)

theorem side_dist (s : side a b x = side a b y) :
    |x-y| = |near a b x-near a b y| := by
  unfold side at s
  unfold near
  by_cases h : x-a ≤ b-x
  · have k : y-a ≤ b-y := of_decide_eq_true (s ▸ decide_eq_true h)
    rw [min_eq_left h,min_eq_left k,sub_sub_sub_cancel_right]
  have k : ¬ y-a ≤ b-y := fun v => h (of_decide_eq_true (s.symm ▸ decide_eq_true v))
  rw [min_eq_right (le_of_not_ge h),min_eq_right (le_of_not_ge k),sub_sub_sub_cancel_left,abs_sub_comm]

theorem levels (_q : 0 < Q) (mq : m ≤ Q^36) {d : ℝ}
    (l : 1 ≤ (m:ℝ)*d) (h : d ≤ 1) :
    ∃ k : ℕ, k ≤ 36*Q ∧ (2:ℝ)^k ≤ m*d ∧ m*d < 2*(2:ℝ)^k := by
  obtain ⟨k,u,v⟩ := exists_nat_pow_near l (by norm_num : (1:ℝ)<2)
  refine ⟨k,?_,u,by rwa [pow_succ'] at v⟩
  have e : (Q:ℝ) ≤ 2^Q := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) Q
    norm_num at t
    linarith
  have w : (2:ℝ)^k ≤ 2^(36*Q) := calc
    _ ≤ (m:ℝ) := u.trans (mul_le_of_le_one_right (by positivity) h)
    _ ≤ (Q:ℝ)^36 := by exact_mod_cast mq
    _ ≤ ((2:ℝ)^Q)^36 := pow_le_pow_left₀ (by positivity) e _
    _ = _ := by rw [← pow_mul,mul_comm]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp w

theorem bin_floor {z d : ℝ} {N : ℕ} (pos : 0 < z) (l : z ≤ d) (h : d < 2*z)
    (p : 0 < N) :
    ∃ j : ℕ, j < 2*N ∧ (j:ℝ)*z ≤ d*N ∧ d*N < (j+1:ℝ)*z := by
  let y := d*N/z
  have yl : 0 ≤ y := div_nonneg (mul_nonneg (pos.le.trans l) (by positivity)) pos.le
  refine ⟨⌊y⌋₊,?_,(le_div_iff₀ pos).mp (Nat.floor_le yl),
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one y)⟩
  apply (Nat.floor_lt yl).mpr
  change d*N/z < _
  rw [div_lt_iff₀ pos]
  push_cast
  nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < (N:ℝ))]

end Orchard.ZeroCount
