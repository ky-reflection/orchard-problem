import Orchard.ArcCosine
import Orchard.ArcRepresentations

/-!
# A short interval for the light rows

The first test uses a semicircle about zero. When that test fails, a
directed representation with a small pair of charges certifies that
the raw principal-argument difference cannot run the long way round.
-/

namespace Orchard

open Finset OrchardFibre Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {w : Frame} {κ p : G} {A : Finset G} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ} {H : AddSubgroup G}
  {f : G → ℂ} {τ : ℂ}

theorem arc_simple_case {R b a c : ℝ}
    (ha : |a| ≤ π) (hc : |c| ≤ π)
    (hraw : R^2 - 2*b^2 ≤ R^2 * cos ((a-c)/2)) (ht : 2*b^2 < R^2) :
    |a-c| < π := by
  by_contra! hn
  have hc' : cos ((a-c)/2) ≤ 0 := by
    rw [← cos_abs, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [abs_sub a c, pi_pos])
  linarith only [hraw, ht, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hc']

/-- All inputs are on the integer scale used by the checked frame. -/
theorem arc_extra_case {r b v z d e : ℤ} {a c x y : ℝ}
    (hr : 0 < r) (hv : 0 ≤ v) (hd : v ≤ d) (he : v ≤ e) (hde : d + e ≤ v+z)
    (ht : r*r ≤ 18*b*b) (hb : 0 ≤ b) (hb' : 3*b < r)
    (hz : 9*(v*v+z*z) < r*r)
    (hcheck : (18*b*b+9*v*z-r*r)^2 < (r*r-9*v*v)*(r*r-9*z*z))
    (ha : |a| ≤ π) (hc : |c| ≤ π) (hx : |x| ≤ π) (hy : |y| ≤ π)
    (hraw : (r:ℝ)^2 - 2*(3*(b:ℝ))^2 ≤ (r:ℝ)^2 * cos ((a-c)/2))
    (hs : (r:ℝ) * sin (|x|/2) ≤ 3*(d:ℝ)) (hs' : (r:ℝ) * sin (|y|/2) ≤ 3*(e:ℝ))
    (hh : cos (a-c) = cos (x-y)) :
    |a-c| < π := by
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr.le
  have hv' : 0 ≤ 3*(v:ℝ) := by positivity
  have hd' : 3*(v:ℝ) ≤ 3*d := by exact_mod_cast (Int.mul_le_mul_of_nonneg_left hd (by decide : (0:ℤ) ≤ 3))
  have he' : 3*(v:ℝ) ≤ 3*e := by exact_mod_cast (Int.mul_le_mul_of_nonneg_left he (by decide : (0:ℤ) ≤ 3))
  have hsum : 3*(d:ℝ)+3*e ≤ 3*v+3*z := by exact_mod_cast (show 3*d+3*e ≤ 3*v+3*z by omega)
  have hlow : 0 ≤ 2*(3*(b:ℝ))^2-(r:ℝ)^2 := by
    have := Int.cast_le (R := ℝ) |>.mpr ht
    push_cast at this
    linarith
  have hhigh : 2*(3*(b:ℝ))^2-(r:ℝ)^2 ≤ (r:ℝ)^2 := by
    have hb₁ : 3*(b:ℝ) ≤ r := by exact_mod_cast hb'.le
    linarith only [pow_le_pow_left₀ (by positivity) hb₁ 2]
  have hz' : (3*(z:ℝ))^2 ≤ (r:ℝ)^2 := by
    have := Int.cast_lt (R := ℝ) |>.mpr hz
    push_cast at this
    linarith only [this, sq_nonneg (v:ℝ)]
  have ha' := arc_determinant hv' hd' he' hsum hlow hhigh hz' (by
    have := Int.cast_lt (R := ℝ) |>.mpr hcheck
    push_cast at this
    linarith only [this])
  have h₂ : (3*(e:ℝ))^2 ≤ (r:ℝ)^2 :=
    (pow_le_pow_left₀ (hv'.trans he') (by linarith only [hsum, hd'] : 3*(e:ℝ) ≤ 3*z) 2).trans hz'
  exact arc_short_of_rep ha hc hh hraw
    (arc_half_cos hr' h₂ hx hy hs hs' ha')

namespace ArcBudget

theorem pivot_sine (hl : ArcLabel κ (arcCore A H p) (arcPivots w κ A) w.r f τ)
    (hp : arcPivots w κ A ⊆ arcCore A H p) (hc : κ-(p+p)-p ∈ H)
    {x : G} (hx : x ∈ arcPivots w κ A) :
    (w.r:ℝ) * sin (|arcArg (arcCore A H p) f τ x|/2) ≤ 3 * (w.b:ℝ) := by
  have hm := missingRow_core_le (A := A) hc (mem_arcCore.mp (hp hx)).2
  have hd : ((missingRow κ (arcCore A H p) x).card : ℤ) ≤ w.b :=
    (Int.ofNat_le.mpr hm).trans (mem_filter.mp hx).2
  exact (hl.sine_bound (hp hx)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))

theorem core_sine (h : ArcBudget w κ A k D degree)
    (hl : ArcLabel κ (arcCore A H p) (arcPivots w κ A) w.r f τ)
    (hc : κ-(p+p)-p ∈ H) {x : G} (hx : x ∈ arcCore A H p) :
    (w.r:ℝ) * sin (|arcArg (arcCore A H p) f τ x|/2) ≤ 3 * ((w.c+degree x:ℤ):ℝ) := by
  obtain ⟨hx₁,hx₂⟩ := mem_arcCore.mp hx
  have hm := missingRow_core_le (A := A) hc hx₂
  have hd := (Int.ofNat_le.mpr hm).trans (h.row_bound hx₁)
  exact (hl.sine_bound hx).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))

theorem short (h : ArcBudget w κ A k D degree) (hw : w.Ready)
    (hp : arcPivots w κ A ⊆ arcCore A H p)
    (hl : ArcLabel κ (arcCore A H p) (arcPivots w κ A) w.r f τ)
    {x y : G} (hx : x ∈ arcPivots w κ A) (hy : y ∈ arcPivots w κ A) :
    |arcArg (arcCore A H p) f τ x - arcArg (arcCore A H p) f τ y| < π := by
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]; exact pi_pos
  have hc := h.core_closed hw hp
  have ha (x : G) : |arcArg (arcCore A H p) f τ x| ≤ π := Complex.abs_arg_le_pi _
  have h₁ := pivot_sine hl hp hc hx
  have h₂ := pivot_sine hl hp hc hy
  have hw₀ := hw
  obtain ⟨hk, _, hb, _, hr, _, hcheck, _⟩ := hw
  have hr' : (0:ℝ) ≤ w.r := by exact_mod_cast hr.le
  have hraw := arc_raw_cos hr' (ha x) (ha y) h₁ h₂
  by_cases ht : 18*w.b*w.b < w.r*w.r
  · apply arc_simple_case (ha x) (ha y) hraw
    have := Int.cast_lt (R := ℝ) |>.mpr ht
    push_cast at this
    linarith only [this]
  have ht' := hcheck.resolve_left ht
  obtain ⟨z, hz, t, ht₀, hdiff, hdeg⟩ := h.pivot_rep
    hw₀ hp hy hx hxy
  have h₃ := h.core_sine hl hc ht₀
  have h₄ := h.core_sine hl hc hz
  have heq := hl.cos_sub hr (hp hx) (hp hy) ht₀ hz hdiff
  obtain ⟨hb', hz', htest⟩ := ht'
  have hv : 0 ≤ w.c + w.ep := by unfold Frame.c Frame.ep; split <;> omega
  have hz₁ := h.mandatory (mem_arcCore.mp hz).1
  have ht₁ := h.mandatory (mem_arcCore.mp ht₀).1
  exact arc_extra_case (d := w.c+degree t) (e := w.c+degree z) (v := w.c+w.ep) (z := w.c+w.ep+2*((w.G-w.m*w.ep)/w.a))
    hr hv (by omega) (by omega) (by omega) (le_of_not_gt ht)
    (by unfold Frame.c at hb; omega) hb' hz' htest (ha x) (ha y) (ha t) (ha z) hraw h₃ h₄ heq

end ArcBudget
end Orchard

#print axioms Orchard.arc_simple_case
#print axioms Orchard.arc_extra_case
#print axioms Orchard.ArcBudget.pivot_sine
#print axioms Orchard.ArcBudget.core_sine
#print axioms Orchard.ArcBudget.short
