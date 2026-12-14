import Orchard.ArcAngles

/-!
# The long-way-round test by the law of cosines

Work in the scale of the frame with radius r and row ceilings 3b.
Two charges p and q are each at least v and have sum at most v+w.
The worst determinant for an angular separation occurs at v and w.
This polynomial identity avoids a separate convexity theorem for
the inverse sine.
-/

namespace Orchard

open Real

/-- Fix the sum first, then move one charge to its minimum. -/
theorem arc_determinant {R T v w p q : ℝ}
    (hv : 0 ≤ v) (hp : v ≤ p) (hq : v ≤ q) (hs : p + q ≤ v + w)
    (ht : 0 ≤ T) (ht' : T ≤ R^2) (hw : w^2 ≤ R^2)
    (hd : (v*w + T)^2 < (R^2-v^2)*(R^2-w^2)) :
    (p*q + T)^2 < (R^2-p^2)*(R^2-q^2) := by
  let u := v+w-p
  have hp' : 0 ≤ p := hv.trans hp
  have hq' : 0 ≤ q := hv.trans hq
  have hu : q ≤ u := by unfold u; linarith
  have hw' : p ≤ w := by linarith
  have hr : 0 ≤ R^2-p^2 := sub_nonneg.mpr ((pow_le_pow_left₀ hp' hw' 2).trans hw)
  have he : (R^2-p^2)*(R^2-u^2) - (p*u + T)^2 =
      (R^2-v^2)*(R^2-w^2) - (v*w + T)^2 + 2*(R^2-T)*(p-v)*(w-p) := by
    unfold u
    ring
  have ha := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht'))
    (sub_nonneg.mpr hp)) (sub_nonneg.mpr hw')
  have h₁ : (p*q+T)^2 ≤ (p*u+T)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_left hu hp') _) 2
  have h₂ : (R^2-p^2)*(R^2-u^2) ≤ (R^2-p^2)*(R^2-q^2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hq' hu 2) _) hr
  linarith only [h₁, h₂, hd, ha, he]

private theorem half_cos_bounds {R p a : ℝ} (hr : 0 ≤ R) (ha : |a| ≤ π)
    (hs : R * sin (|a|/2) ≤ p) :
    |R * sin (a/2)| ≤ p ∧ 0 ≤ R * cos (a/2) ∧ R^2-p^2 ≤ (R * cos (a/2))^2 := by
  have ht : |R * sin (a/2)| ≤ p := by
    rw [abs_mul, abs_of_nonneg hr, abs_sin_eq_sin_abs_of_abs_le_pi, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    · exact hs
    · rw [abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
      linarith [pi_pos]
  have ha' := abs_le.mp ha
  have hp := (abs_nonneg _).trans ht
  refine ⟨ht, mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩), ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  linarith only [hh, congrArg (fun z => R^2 * z) (sin_sq_add_cos_sq (a/2))]

/-- A lower bound for the cosine of half the directed separation. -/
theorem arc_half_cos {R T p q a b : ℝ}
    (hr : 0 ≤ R) (hq : q^2 ≤ R^2)
    (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hs : R * sin (|a|/2) ≤ p) (hs' : R * sin (|b|/2) ≤ q)
    (hd : (p*q + T)^2 < (R^2-p^2)*(R^2-q^2)) :
    T < R^2 * cos ((a-b)/2) := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := half_cos_bounds hr ha hs
  obtain ⟨hb₁,hb₂,hb₃⟩ := half_cos_bounds hr hb hs'
  have hp' := (abs_nonneg _).trans ha₁
  have hq' := (abs_nonneg _).trans hb₁
  have hcos : p*q + T < (R*cos (a/2))*(R*cos (b/2)) := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ha₂ hb₂)
    rw [mul_pow]
    exact hd.trans_le (mul_le_mul ha₃ hb₃ (sub_nonneg.mpr hq) (sq_nonneg _))
  have hsin : -(p*q) ≤ (R*sin (a/2))*(R*sin (b/2)) :=
    (abs_le.mp (by rw [abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) hp')).1
  rw [sub_div, cos_sub]
  linarith only [hcos, hsin]

theorem arc_raw_cos {R b a c : ℝ} (hr : 0 ≤ R)
    (ha : |a| ≤ π) (hc : |c| ≤ π)
    (hs : R * sin (|a|/2) ≤ b) (hs' : R * sin (|c|/2) ≤ b) :
    R^2 - 2*b^2 ≤ R^2 * cos ((a-c)/2) := by
  have hl (x : ℝ) (hx : |x| ≤ π) (ht : R * sin (|x|/2) ≤ b) :
      R^2 - 2*b^2 ≤ R^2 * cos |x| := by
    have hs₀ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ |x|/2 by positivity)
      (show |x|/2 ≤ π by linarith [pi_pos])
    have hq := pow_le_pow_left₀ (mul_nonneg hr hs₀) ht 2
    rw [mul_pow, sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero] at hq
    linarith
  rw [← cos_abs ((a-c)/2)]
  have hh : |(a-c)/2| ≤ max |a| |c| := by
    rw [abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    linarith [abs_sub a c, le_max_left |a| |c|, le_max_right |a| |c|]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (max_le ha hc) hh) (sq_nonneg R))
  rcases max_choice |a| |c| with h | h
  · rw [h]; exact hl a ha hs
  · rw [h]; exact hl c hc hs'

theorem arc_short_of_rep {R b a c x y : ℝ}
    (ha : |a| ≤ π) (hc : |c| ≤ π) (hh : cos (a-c) = cos (x-y))
    (hraw : R^2 - 2*b^2 ≤ R^2 * cos ((a-c)/2))
    (he : 2*b^2-R^2 < R^2 * cos ((x-y)/2)) :
    |a-c| < π := by
  by_contra! hn
  have hc' : cos ((a-c)/2) ≤ 0 := by
    rw [← cos_abs, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [abs_sub a c, pi_pos])
  have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hc'
  have hd : cos ((a-c)/2)^2 = cos ((x-y)/2)^2 := by
    have h₁ := cos_two_mul ((a-c)/2)
    have h₂ := cos_two_mul ((x-y)/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h₁ h₂
    linarith only [h₁,h₂,hh]
  have hlt : -(R^2 * cos ((a-c)/2)) < R^2 * cos ((x-y)/2) := by linarith
  have hs := pow_lt_pow_left₀ hlt (neg_nonneg.mpr hu) (show 2 ≠ 0 by decide)
  rw [neg_sq, mul_pow, mul_pow, hd] at hs
  exact lt_irrefl _ hs

end Orchard

#print axioms Orchard.arc_determinant
#print axioms Orchard.arc_half_cos
#print axioms Orchard.arc_raw_cos
#print axioms Orchard.arc_short_of_rep
