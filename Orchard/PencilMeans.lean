import Orchard.PencilRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A Cauchy witness in every gap between marks

At the two extreme roots of the depressed cubic, the invariant
differentials have ratio (z-y)/(y-x). Cauchy's mean value theorem
therefore gives a direction inside the gap with the prescribed
ratio. Endpoint branches need only be continuous there, so a simple
tangency at a marked direction is allowed.
-/

noncomputable section
open Polynomial Set

namespace Orchard.PencilProfile

variable {p : PencilProfile} {t x y z a b : ℝ}

def value (p : PencilProfile) (t x : ℝ) : ℝ := x^3-3*p.P.eval t*x+p.Q.eval t

structure Three (p : PencilProfile) (t x y z : ℝ) : Prop where
  xy : x < y
  yz : y < z
  left : p.value t x = 0
  middle : p.value t y = 0
  right : p.value t z = 0

theorem two_roots (hne : x ≠ y) (hx : p.value t x = 0) (hy : p.value t y = 0) :
    x^2+x*y+y^2=3*p.P.eval t := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  unfold value at hx hy
  linarith only [hx,hy]

theorem Three.sum (h : p.Three t x y z) : x+y+z=0 := by
  have h₁ := two_roots h.xy.ne h.left h.middle
  have h₂ := two_roots h.yz.ne h.middle h.right
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h.xy.trans h.yz).ne)
  rw [mul_zero]
  linarith only [h₁,h₂]

theorem Three.hit (h : p.Three t x y z) (ha : 0 < a) (hb : 0 < b)
    (hr : a*(y-x)=b*(z-y)) : p.Hits a b t := by
  let u := (y-x)/b
  have h₁ : y-x=b*u := (mul_div_cancel₀ _ hb.ne').symm
  have h₂ : z-y=a*u := by
    apply mul_left_cancel₀ hb.ne'
    rw [← hr,mul_left_comm b,← h₁]
  have hx : x=-(a+2*b)*u/3 := by linarith only [h.sum,h₁,h₂]
  have hy : y=(b-a)*u/3 := by linarith only [h.sum,h₁,h₂]
  have hP := two_roots h.xy.ne h.left h.middle
  rw [hx,hy] at hP
  have hP' : p.P.eval t=(a^2+a*b+b^2)*(u/3)^2 := by linarith only [hP]
  have hQ := h.middle
  rw [value,hP',hy] at hQ
  have hQ' : p.Q.eval t=(b-a)*(a+2*b)*(2*a+b)*(u/3)^3 := by linarith only [hQ]
  unfold Hits ratio
  rw [hP',hQ',mul_pow (a^2+a*b+b^2),← mul_assoc,
    div_mul_cancel₀ _ (show (a^2+a*b+b^2)^3 ≠ 0 by positivity)]
  ring

/-- The two derivatives are measured with the same normalization.
The common scale may be negative when the direction chart is reversed. -/
structure Gap (p : PencilProfile) (a b l r : ℝ) where
  nonempty : l < r
  F : ℝ → ℝ
  G : ℝ → ℝ
  dF : ℝ → ℝ
  dG : ℝ → ℝ
  left : ContinuousOn F (Icc l r)
  right : ContinuousOn G (Icc l r)
  first : ∀ t ∈ Ioo l r, HasDerivAt F (dF t) t
  second : ∀ t ∈ Ioo l r, HasDerivAt G (dG t) t
  increments : b*(F r-F l) = a*(G r-G l)
  moved : G r-G l ≠ 0
  speed : ∀ t ∈ Ioo l r, ∃ x y z, p.Three t x y z ∧ dG t ≠ 0 ∧
    (y-x)*dF t=(z-y)*dG t

theorem Gap.hit {l r : ℝ} (g : p.Gap a b l r) (ha : 0 < a) (hb : 0 < b) :
    ∃ t ∈ Ioo l r, p.Hits a b t := by
  obtain ⟨t,ht,hc⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g.F g.dF g.nonempty
    g.left g.first g.G g.dG g.right g.second
  obtain ⟨x,y,z,hr,hn,he⟩ := g.speed t ht
  have h₁ : b*g.dF t=a*g.dG t := by
    apply mul_left_cancel₀ g.moved
    rw [mul_left_comm,hc,← mul_assoc,g.increments]
    ring
  refine ⟨t,ht,hr.hit ha hb ?_⟩
  apply mul_right_cancel₀ hn
  rw [mul_assoc a,mul_left_comm a,← h₁,mul_left_comm,he,mul_assoc]

end Orchard.PencilProfile

#print axioms Orchard.PencilProfile.Three.hit
#print axioms Orchard.PencilProfile.Gap.hit
