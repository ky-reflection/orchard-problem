import Orchard.CubicStar

/-!
# A regular expression for the third point near a tangent

For fixed P the secant formula vanishes at its base point P. Choose a
tangent vector U and a transverse vector T. In the coordinates
X = aP + bU + cT the equation is b² M + c L = 0, with L(P) nonzero.
Thus L X = a L P + b W for W = L U - b M T. Removing the common
factor in the secant formula gives a polynomial representative which
specializes to the tangent formula at P.
-/

noncomputable section

namespace Orchard.ProjectiveCubic

open Homogeneous (det)
open OrchardPlane (Form)

section Representatives

variable {C : Curve} {p q : Pt C} {P Q U X : Homogeneous} {a b m : ℝ} {F : Form ℝ}

def Represents (p : Pt C) (X : Homogeneous) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ X = p.rep.scale c

theorem represents_self (p : Pt C) : Represents p p.rep :=
  ⟨1,one_ne_zero,Homogeneous.ext (one_mul _).symm (one_mul _).symm (one_mul _).symm⟩

theorem Represents.scale (h : Represents p X) (ha : a ≠ 0) : Represents p (X.scale a) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨a*c,mul_ne_zero ha hc,Homogeneous.scale_scale _ _ _⟩

theorem Represents.of_scale (h : Represents p (X.scale a)) (ha : a ≠ 0) : Represents p X := by
  have he : (X.scale a).scale a⁻¹ = X := by
    rw [Homogeneous.scale_scale,inv_mul_cancel₀ ha]
    exact Homogeneous.ext (one_mul _) (one_mul _) (one_mul _)
  exact he ▸ h.scale (inv_ne_zero ha)

theorem Represents.zero (h : Represents p X) : value C.F X = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  rw [value_scale,p.zero,mul_zero]

theorem Represents.unique (hp : Represents p X) (hq : Represents q X) : p = q := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,he'⟩ := hq
  apply Pt.eq_of_scale (a := b⁻¹*a)
  rw [← Homogeneous.scale_scale,← he,he',Homogeneous.scale_scale,inv_mul_cancel₀ hb]
  exact Homogeneous.ext (one_mul _).symm (one_mul _).symm (one_mul _).symm

theorem Represents.eq_of_scaled_rep (h : Represents q (p.rep.scale a)) : p = q := by
  by_cases ha : a = 0
  · obtain ⟨b,hb,he⟩ := h
    subst a
    have hh := congrArg (fun X => X.scale b⁻¹) he
    rw [Homogeneous.scale_scale,Homogeneous.scale_scale,inv_mul_cancel₀ hb,mul_zero] at hh
    have hv := q.normal.valid
    have hx := congrArg Homogeneous.x hh
    have hy := congrArg Homogeneous.y hh
    have hz := congrArg Homogeneous.z hh
    simp only [Homogeneous.scale,zero_mul,one_mul] at hx hy hz
    exact False.elim (by simp [Homogeneous.Valid,← hx,← hy,← hz] at hv)
  · exact (represents_self p).unique (h.of_scale ha)

theorem secant_scaled (F : Form ℝ) (P X : Homogeneous) (c : ℝ) :
    secant F P (X.scale c) = (secant F P X).scale (c^2) := by
  rw [secant,secant,D_scale,D_scale_right,comb_scale]
  apply Homogeneous.ext <;> dsimp only [comb,Homogeneous.scale] <;> ring1

theorem represents_secant (hpq : p ≠ q) (hx : Represents q X) :
    Represents (star p q) (secant C.F p.rep X) := by
  obtain ⟨b,hb,rfl⟩ := hx
  rw [secant_scaled]
  apply Represents.scale _ (pow_ne_zero 2 hb)
  obtain ⟨a,ha,he⟩ := star_secant hpq
  apply Represents.of_scale (a := a) _ ha
  rw [← he]
  exact represents_self _

theorem represents_residual (hi : Independent p.rep U) (ht : D C.F p.rep U = 0) :
    Represents (star p p) (residual C.F p.rep U) := by
  obtain ⟨a,ha,he⟩ := star_tangent hi ht
  apply Represents.of_scale (a := a) _ ha
  rw [← he]
  exact represents_self _

/-- The algebraic cancellation on the line through P and U. -/
private theorem divide_secant (hp : value F P = 0) (hx : value F (comb P U a b) = 0)
    (hb : b ≠ 0) (hd : D F P U = -b*m) :
    (secant F P (comb P U a b)).scale a =
      (comb P U (value F U) (-a*m)).scale (-(b^3)) := by
  have h₁ : a^2 * D F P U + a*b * D F U P + b^2 * value F U = 0 := by
    apply mul_left_cancel₀ hb
    rw [value_comb,hp] at hx
    linear_combination hx
  rw [secant,D_comb_left,D_comb,D_self,hp,hd]
  rw [hd] at h₁
  apply Homogeneous.ext
  · dsimp only [Homogeneous.scale,comb]
    linear_combination b * P.x * h₁
  · dsimp only [Homogeneous.scale,comb]
    linear_combination b * P.y * h₁
  · dsimp only [Homogeneous.scale,comb]
    linear_combination b * P.z * h₁

structure Frame (p : Pt C) where
  tangent : Homogeneous
  transverse : Homogeneous
  independent : Independent p.rep tangent
  tangent_zero : D C.F p.rep tangent = 0
  transverse_ne : D C.F p.rep transverse ≠ 0

theorem frame_nonempty (p : Pt C) : Nonempty (Frame p) := by
  obtain ⟨U,hi,ht⟩ := tangent_direction p.zero p.normal.valid p.smooth
  obtain ⟨T,hT⟩ := p.smooth
  exact ⟨⟨U,T,hi,ht,hT⟩⟩

end Representatives

namespace Frame

variable {C : Curve} {p q : Pt C} {X : Homogeneous} (f : Frame p)

def delta := det p.rep f.tangent f.transverse

theorem delta_ne : f.delta ≠ 0 := by
  intro hd
  obtain ⟨a,b,h⟩ := f.independent.span hd
  apply f.transverse_ne
  rw [h,D_comb,D_self,p.zero,f.tangent_zero]
  ring1

def a (X : Homogeneous) := det X f.tangent f.transverse / f.delta
def b (X : Homogeneous) := det p.rep X f.transverse / f.delta
def c (X : Homogeneous) := det p.rep f.tangent X / f.delta

def base (X : Homogeneous) := comb p.rep f.tangent (f.a X) (f.b X)

def M (X : Homogeneous) :=
  f.a X * D C.F f.tangent p.rep + f.b X * value C.F f.tangent

def L (X : Homogeneous) :=
  D C.F (f.base X) f.transverse + f.c X * D C.F f.transverse (f.base X) +
    (f.c X)^2 * value C.F f.transverse

def W (X : Homogeneous) := comb f.tangent f.transverse (f.L X) (-(f.b X) * f.M X)

/-- The polynomial representative after removing the vanishing factor. -/
def regular (X : Homogeneous) :=
  comb p.rep (f.W X) (value C.F (f.W X))
    (-(f.a X * f.L X) * (f.M X * D C.F p.rep f.transverse))

theorem a_self : f.a p.rep = 1 := div_self f.delta_ne
theorem b_self : f.b p.rep = 0 := by simp [b]
theorem c_self : f.c p.rep = 0 := by simp [c]

theorem base_self : f.base p.rep = p.rep := by
  rw [base,a_self,b_self,comb_zero_right]
  exact Homogeneous.ext (one_mul _) (one_mul _) (one_mul _)

theorem M_self : f.M p.rep = D C.F f.tangent p.rep := by
  rw [M,a_self,b_self,one_mul,zero_mul,add_zero]

theorem L_self : f.L p.rep = D C.F p.rep f.transverse := by
  simp [L,base_self,c_self]

theorem W_self : f.W p.rep = f.tangent.scale (f.L p.rep) := by
  rw [W,b_self,neg_zero,zero_mul,comb_zero_right]

theorem regular_self :
    f.regular p.rep = (residual C.F p.rep f.tangent).scale ((f.L p.rep)^3) := by
  rw [regular,W_self,a_self,M_self,← L_self,value_scale,residual,comb_scale]
  apply Homogeneous.ext <;> dsimp only [comb,Homogeneous.scale] <;> ring1

theorem regular_center : Represents (star p p) (f.regular p.rep) := by
  rw [regular_self,L_self]
  exact (represents_residual f.independent f.tangent_zero).scale
    (pow_ne_zero 3 f.transverse_ne)

theorem decomposition (X : Homogeneous) :
    X = comb (f.base X) f.transverse 1 (f.c X) := by
  apply Homogeneous.ext <;> dsimp only [base,comb,a,b,c] <;>
    rw [one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← add_div,← add_div,eq_div_iff f.delta_ne] <;>
    dsimp only [delta,det] <;> ring1

theorem equation (X : Homogeneous) :
    value C.F X = (f.b X)^2 * f.M X + f.c X * f.L X := by
  calc
    _ = value C.F (comb (f.base X) f.transverse 1 (f.c X)) :=
      congrArg _ (f.decomposition X)
    _ = _ := by
      rw [value_comb,M,L,base,value_comb,p.zero,f.tangent_zero]
      ring1

private theorem combine (P U T : Homogeneous) (a b c l m : ℝ)
    (h : b^2*m + c*l = 0) :
    (comb (comb P U a b) T 1 c).scale l = comb P (comb U T l (-b*m)) (a*l) b := by
  apply Homogeneous.ext
  · dsimp only [Homogeneous.scale,comb]
    linear_combination T.x*h
  · dsimp only [Homogeneous.scale,comb]
    linear_combination T.y*h
  · dsimp only [Homogeneous.scale,comb]
    linear_combination T.z*h

theorem rescaled (hz : value C.F X = 0) :
    X.scale (f.L X) = comb p.rep (f.W X) (f.a X*f.L X) (f.b X) := by
  have he := f.equation X
  rw [hz] at he
  exact (congrArg (fun Y => Y.scale (f.L X)) (f.decomposition X)).trans
    (combine _ _ _ _ _ _ _ _ he.symm)

theorem W_tangent (X : Homogeneous) :
    D C.F p.rep (f.W X) = -(f.b X) * (f.M X * D C.F p.rep f.transverse) := by
  rw [W,D_comb,f.tangent_zero]
  ring1

/-- The representative is correct throughout a neighbourhood cut out
    by two nonvanishing scalar polynomials. -/
theorem regular_spec (hx : Represents q X) (hpq : p ≠ q)
    (ha : f.a X ≠ 0) (hl : f.L X ≠ 0) : Represents (star p q) (f.regular X) := by
  have hr := hx.scale hl
  rw [f.rescaled hx.zero] at hr
  have hb : f.b X ≠ 0 := by
    intro he
    rw [he,comb_zero_right] at hr
    exact hpq hr.eq_of_scaled_rep
  have hs := (represents_secant hpq hr).scale (mul_ne_zero ha hl)
  rw [divide_secant p.zero hr.zero hb (f.W_tangent X)] at hs
  exact hs.of_scale (neg_ne_zero.mpr (pow_ne_zero 3 hb))

end Frame
end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Frame.regular_center
#print axioms Orchard.ProjectiveCubic.Frame.regular_spec
