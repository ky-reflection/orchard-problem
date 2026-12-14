import Orchard.ArcWindow

/-!
# The radius of the two selected endpoints

An outside midpoint forces the complementary sine bound. For an
outside point with two represented differences, the triple-angle
bound works for the entire possible range of the radius.
-/

noncomputable section

namespace Orchard

open Finset Real

def arcRadius (w : OrchardFibre.Frame) (t : ℤ) := arcsin (3 * (t:ℝ) / w.r)

theorem arc_radius_bounds {w : OrchardFibre.Frame} {t : ℤ}
    (hr : 0 < w.r) (ht : 0 ≤ t) (ht' : 3*t < w.r) :
    0 ≤ arcRadius w t ∧ arcRadius w t < π/2 ∧
      (w.r:ℝ) * sin (arcRadius w t) = 3 * (t:ℝ) := by
  have hr' : 0 < (w.r:ℝ) := by exact_mod_cast hr
  have h₀ : 0 ≤ 3 * (t:ℝ) / w.r := by positivity
  have h₁ : 3 * (t:ℝ) / w.r < 1 := by
    rw [div_lt_one hr']
    exact_mod_cast ht'
  unfold arcRadius
  exact ⟨arcsin_nonneg.mpr h₀, not_le.mp fun he => h₁.not_ge (pi_div_two_le_arcsin.mp he),
    by rw [sin_arcsin (by linarith) h₁.le, mul_div_cancel₀ _ hr'.ne']⟩

theorem arc_midpoint_sq {r t : ℤ} {d : ℕ} {x α : ℝ}
    (hr : 0 < r) (ha : 0 ≤ α) (ha' : α ≤ π/2)
    (he : (r:ℝ) * sin α = 3 * (t:ℝ))
    (hx : |x| ≤ π) (hx' : π - 2*α ≤ |x|) (hd : (r:ℝ) * sin (|x|/2) ≤ 3*d) :
    r^2 ≤ 9*(t^2+(d:ℤ)^2) := by
  have hr' : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have ht : cos α ≤ sin (|x|/2) := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hcos : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha'⟩
  have hh := pow_le_pow_left₀ (mul_nonneg hr' hcos)
    ((mul_le_mul_of_nonneg_left ht hr').trans hd) 2
  have hsum : (r:ℝ)^2 = ((r:ℝ)*sin α)^2 + ((r:ℝ)*cos α)^2 := by
    rw [mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one]
  rw [he] at hsum
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  linarith only [hh,hsum]

theorem arc_triple_sine {r t : ℤ} {d : ℕ} {x α : ℝ}
    (hr : 0 < r) (ha : α ≤ π/2) (he : (r:ℝ) * sin α = 3 * (t:ℝ))
    (hx : |x| ≤ π) (hx' : 2*π - 6*α ≤ |x|) (hd : (r:ℝ) * sin (|x|/2) ≤ 3*d) :
    3*t - 36*t*t*t/(r*r) ≤ (d:ℤ) := by
  have hr' : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have ht : sin (3*α) ≤ sin (|x|/2) := by
    rw [← sin_pi_sub (3*α)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht hr').trans hd)
    (sq_nonneg (r:ℝ))
  have he' : (r:ℝ)^2 * ((r:ℝ)*sin (3*α)) = 9*(r:ℝ)^2*t-108*(t:ℝ)^3 := by
    rw [sin_three_mul, show (r:ℝ)^2 * ((r:ℝ)*(3*sin α-4*sin α^3)) =
      3*(r:ℝ)^2*((r:ℝ)*sin α)-4*((r:ℝ)*sin α)^3 by ring, he]
    ring
  rw [he'] at hh
  rw [sub_le_comm]
  apply (Int.le_ediv_iff_mul_le (Int.mul_pos hr hr)).mpr
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  linarith only [hh]

namespace ArcWindow

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b x : G} {A U : Finset G} {ψ : G → ℝ}

variable (h : ArcWindow w κ A U ψ a b)
include h

theorem radius :
    let t := w.c + arcPrice w κ A a b
    0 ≤ arcRadius w t ∧ arcRadius w t < π/2 ∧
      (w.r:ℝ) * sin (arcRadius w t) = 3 * (t:ℝ) := by
  intro t
  obtain ⟨hk,_,_,_,hr,_,ht,_⟩ := h.ready
  obtain ⟨hq,hq'⟩ := h.price
  have hb : 3*w.b < w.r := by
    rcases ht with h₁|h₂
    · by_contra! he
      have := pow_le_pow_left₀ hr.le he 2
      linarith only [this,h₁,sq_nonneg w.b]
    exact h₂.1
  apply arc_radius_bounds hr
  · unfold t OrchardFibre.Frame.c
    omega
  · unfold OrchardFibre.Frame.d at hq'
    unfold t
    omega

theorem inside_bound (hx : x ∈ arcInside U ψ a b) :
    |ψ x| ≤ 2 * arcRadius w (w.c + arcPrice w κ A a b) := by
  let t := w.c + arcPrice w κ A a b
  have hr : 0 < (w.r:ℝ) := by exact_mod_cast h.ready.2.2.2.2.1
  have hend (z : G) (hz : z ∈ U) (hd : ((missingRow κ A z).card : ℤ) ≤ t) :
      |ψ z| ≤ 2 * arcRadius w t := by
    have hs := (h.sine _ hz).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd : ((missingRow κ A z).card:ℝ) ≤ t)
        (by norm_num))
    have hp : |ψ z|/2 ∈ Set.Ioc (-(π/2)) (π/2) :=
      ⟨by linarith [abs_nonneg (ψ z),pi_pos],by linarith [h.abs_le z]⟩
    have ht := (le_arcsin_iff_sin_le' hp).mpr
      (show sin (|ψ z|/2) ≤ 3*(t:ℝ)/w.r from (le_div_iff₀ hr).mpr (by linarith only [hs]))
    unfold arcRadius
    linarith only [ht]
  obtain ⟨ha,hb⟩ := h.losses
  obtain ⟨_,hx₁,hx₂⟩ := mem_arcInside.mp hx
  exact _root_.abs_le.mpr
    ⟨(_root_.abs_le.mp (hend _ (h.pivots h.left) ha)).1.trans hx₁,
      hx₂.trans (_root_.abs_le.mp (hend _ (h.pivots h.right) hb)).2⟩

end ArcWindow
end Orchard

#print axioms Orchard.arc_radius_bounds
#print axioms Orchard.arc_midpoint_sq
#print axioms Orchard.arc_triple_sine
#print axioms Orchard.ArcWindow.radius
#print axioms Orchard.ArcWindow.inside_bound
