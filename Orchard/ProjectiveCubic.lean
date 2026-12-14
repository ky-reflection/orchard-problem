import Orchard.Chord
import Orchard.CubicLine

/-!
# The real projective completion of a line-free affine cubic

Coordinates are representatives. Two independent representatives span
a projective line, including when both lie at infinity. The homogeneous
polar gives the actual coefficients of the binary cubic on that line.
-/

noncomputable section

namespace Orchard.ProjectiveCubic

open Homogeneous (lift det)
open OrchardPlane (Form many_ordered)

variable {P Q R T : Homogeneous} {a b : ℝ} {F : Form ℝ}

def comb (P Q : Homogeneous) (a b : ℝ) : Homogeneous :=
  ⟨a*P.x+b*Q.x, a*P.y+b*Q.y, a*P.z+b*Q.z⟩

def Independent (P Q : Homogeneous) : Prop := ∃ R, det P Q R ≠ 0

theorem det_flip (P Q R : Homogeneous) : det P Q R = -det Q P R := by
  unfold det
  ring1

theorem det_cycle (P Q R : Homogeneous) : det P Q R = det Q R P := by
  unfold det
  ring1

@[simp] theorem det_repeat (P Q : Homogeneous) : det P P Q = 0 := by
  unfold det
  ring1

@[simp] theorem det_repeat_right (P Q : Homogeneous) : det P Q Q = 0 := by
  rw [det_cycle, det_repeat]

@[simp] theorem det_repeat_outer (P Q : Homogeneous) : det P Q P = 0 := by
  rw [← det_cycle, det_repeat]

theorem det_comb (P Q R T : Homogeneous) (a b : ℝ) :
    det (comb P Q a b) R T = a*det P R T + b*det Q R T := by
  dsimp only [det, comb]
  ring1

theorem det_scale_left (P Q R : Homogeneous) (a : ℝ) :
    det (P.scale a) Q R = a * det P Q R := by
  dsimp only [det, Homogeneous.scale]
  ring1

theorem det_scale_right (P Q R : Homogeneous) (a : ℝ) :
    det P Q (R.scale a) = a * det P Q R := by
  rw [← det_cycle, det_scale_left, det_cycle]

theorem det_valid (h : det P Q R ≠ 0) : P.Valid := by
  by_cases hx : P.x = 0
  · by_cases hy : P.y = 0
    · refine Or.inr (Or.inr ?_)
      intro hz
      exact h (by simp [det,hx,hy,hz])
    · exact Or.inr (Or.inl hy)
  · exact Or.inl hx

theorem Independent.symm (h : Independent P Q) : Independent Q P := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,by rw [det_flip]; exact neg_ne_zero.mpr hT⟩

theorem Independent.valid (h : Independent P Q) : P.Valid := by
  obtain ⟨T,hT⟩ := h
  exact det_valid hT

theorem Independent.ne_scaled (h : Independent P Q) (c : ℝ) : Q ≠ P.scale c := by
  obtain ⟨T,hT⟩ := h
  rintro rfl
  exact hT (by rw [det_flip,det_scale_left,det_repeat]; ring1)

theorem scaled_of_dependent (hp : P.Valid) (h : ¬ Independent P Q) :
    ∃ c : ℝ, Q = P.scale c := by
  have hz (T : Homogeneous) : det P Q T = 0 := by_contra fun hn => h ⟨T,hn⟩
  have hxy : P.x*Q.y = P.y*Q.x := by
    have he := hz ⟨0,0,1⟩
    dsimp only [det] at he
    linear_combination he
  have hxz : P.x*Q.z = P.z*Q.x := by
    have he := hz ⟨0,1,0⟩
    dsimp only [det] at he
    linear_combination -he
  have hyz : P.y*Q.z = P.z*Q.y := by
    have he := hz ⟨1,0,0⟩
    dsimp only [det] at he
    linear_combination he
  rcases hp with hx | hy | hz
  · refine ⟨Q.x/P.x, Homogeneous.ext ?_ ?_ ?_⟩ <;> dsimp only [Homogeneous.scale]
    · rw [div_mul_cancel₀ _ hx]
    · rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm Q.y,hxy,mul_comm]
    · rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm Q.z,hxz,mul_comm]
  · refine ⟨Q.y/P.y, Homogeneous.ext ?_ ?_ ?_⟩ <;> dsimp only [Homogeneous.scale]
    · rw [div_mul_eq_mul_div,eq_div_iff hy,mul_comm Q.x,← hxy,mul_comm]
    · rw [div_mul_cancel₀ _ hy]
    · rw [div_mul_eq_mul_div,eq_div_iff hy,mul_comm Q.z,hyz,mul_comm]
  · refine ⟨Q.z/P.z, Homogeneous.ext ?_ ?_ ?_⟩ <;> dsimp only [Homogeneous.scale]
    · rw [div_mul_eq_mul_div,eq_div_iff hz,mul_comm Q.x,← hxz,mul_comm]
    · rw [div_mul_eq_mul_div,eq_div_iff hz,mul_comm Q.y,← hyz,mul_comm]
    · rw [div_mul_cancel₀ _ hz]

theorem Independent.comb_valid (h : Independent P Q) (hab : a ≠ 0 ∨ b ≠ 0) :
    (comb P Q a b).Valid := by
  obtain ⟨T,hT⟩ := h
  rcases hab with ha | hb
  · apply det_valid (Q := Q) (R := T)
    rw [det_comb,det_repeat,mul_zero,add_zero]
    exact mul_ne_zero ha hT
  · apply det_valid (Q := P) (R := T)
    rw [det_comb,det_repeat,mul_zero,zero_add,det_flip Q P]
    exact mul_ne_zero hb (neg_ne_zero.mpr hT)

theorem Independent.span (h : Independent P Q) (hr : det P Q R = 0) :
    ∃ a b : ℝ, R = comb P Q a b := by
  obtain ⟨T,hT⟩ := h
  refine ⟨det R Q T / det P Q T, det P R T / det P Q T, ?_⟩
  apply Homogeneous.ext <;> dsimp only [comb] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hT]
  · dsimp only [det] at hr ⊢
    linear_combination T.x * hr
  · dsimp only [det] at hr ⊢
    linear_combination T.y * hr
  · dsimp only [det] at hr ⊢
    linear_combination T.z * hr

/-- Fix the affine representative at every finite point. At infinity
    use first coordinate one when possible, then second coordinate one. -/
def Normal (P : Homogeneous) : Prop :=
  P.z = 1 ∨ P.z = 0 ∧ (P.x = 1 ∨ P.x = 0 ∧ P.y = 1)

theorem Normal.valid (h : Normal P) : P.Valid := by
  rcases h with hz | ⟨_,hx | ⟨_,hy⟩⟩
  · exact Or.inr (Or.inr (hz ▸ one_ne_zero))
  · exact Or.inl (hx ▸ one_ne_zero)
  · exact Or.inr (Or.inl (hy ▸ one_ne_zero))

theorem normal_lift (p : Point) : Normal (lift p) := Or.inl rfl

theorem normal_unique (hp : Normal P) (hq : Normal Q) (he : Q = P.scale a) :
    P = Q := by
  subst Q
  have ha : a = 1 := by
    unfold Normal at hp hq
    dsimp only [Homogeneous.scale] at hq
    rcases hp with hz | ⟨hz,hx | ⟨hx,hy⟩⟩
    · rw [hz,mul_one] at hq
      rcases hq with h | ⟨h,h'⟩
      · exact h
      · simp [h] at h'
    · simp [hz,hx] at hq
      rcases hq with h | ⟨h,h'⟩
      · exact h
      · simp [h] at h'
    · simpa [hz,hx,hy] using hq
  subst a
  exact Homogeneous.ext (one_mul _).symm (one_mul _).symm (one_mul _).symm

theorem independent_of_ne (hp : Normal P) (hq : Normal Q) (hne : P ≠ Q) :
    Independent P Q := by
  by_contra h
  obtain ⟨_,he⟩ := scaled_of_dependent hp.valid h
  exact hne (normal_unique hp hq he)

theorem exists_normal (hp : P.Valid) : ∃ a : ℝ, a ≠ 0 ∧ Normal (P.scale a) := by
  by_cases hz : P.z = 0
  · by_cases hx : P.x = 0
    · have hy := (hp.resolve_left (not_not.mpr hx)).resolve_right (not_not.mpr hz)
      exact ⟨P.y⁻¹,inv_ne_zero hy,by simp [Normal,Homogeneous.scale,hx,hz,inv_mul_cancel₀ hy]⟩
    · exact ⟨P.x⁻¹,inv_ne_zero hx,by simp [Normal,Homogeneous.scale,hz,inv_mul_cancel₀ hx]⟩
  · exact ⟨P.z⁻¹,inv_ne_zero hz,Or.inl (inv_mul_cancel₀ hz)⟩

/-- Homogenize to degree three, including the terms below degree three. -/
def value (F : Form ℝ) (P : Homogeneous) : ℝ :=
  ((F.c30*P.x+F.c20*P.z)*P.x+F.c10*P.z^2)*P.x + F.c00*P.z^3 +
  ((F.c21*P.x+F.c11*P.z)*P.x+F.c01*P.z^2)*P.y +
  (F.c12*P.x+F.c02*P.z)*P.y^2 + F.c03*P.y^3

def gradient (F : Form ℝ) (P : Homogeneous) : Homogeneous :=
  ⟨(3*F.c30*P.x+2*F.c20*P.z)*P.x + F.c10*P.z^2 +
      (2*F.c21*P.x+F.c11*P.z)*P.y + F.c12*P.y^2,
   (F.c21*P.x+F.c11*P.z)*P.x + F.c01*P.z^2 +
      2*(F.c12*P.x+F.c02*P.z)*P.y + 3*F.c03*P.y^2,
   F.c20*P.x^2 + F.c11*P.x*P.y + F.c02*P.y^2 +
      2*(F.c10*P.x+F.c01*P.y)*P.z + 3*F.c00*P.z^2⟩

def dot (P Q : Homogeneous) := P.x*Q.x + P.y*Q.y + P.z*Q.z

/-- The first polarization is the differential at P evaluated on Q. -/
def D (F : Form ℝ) (P Q : Homogeneous) := dot (gradient F P) Q

def Smooth (F : Form ℝ) (P : Homogeneous) := ∃ Q, D F P Q ≠ 0

theorem value_lift (F : Form ℝ) (p : Point) :
    value F (lift p) = F.value p.1 p.2 := by
  dsimp only [value, lift, Form.value]
  ring1

theorem value_infinity (F : Form ℝ) (t : ℝ) :
    value F ⟨t,1,0⟩ = F.top t := by
  dsimp only [value, Form.top]
  ring1

theorem value_scale (F : Form ℝ) (P : Homogeneous) (a : ℝ) :
    value F (P.scale a) = a^3 * value F P := by
  dsimp only [value, Homogeneous.scale]
  ring1

theorem D_self (F : Form ℝ) (P : Homogeneous) : D F P P = 3 * value F P := by
  dsimp only [D, dot, gradient, value]
  ring1

theorem D_scale (F : Form ℝ) (P Q : Homogeneous) (a : ℝ) :
    D F (P.scale a) Q = a^2 * D F P Q := by
  dsimp only [D, dot, gradient, Homogeneous.scale]
  ring1

theorem D_scale_right (F : Form ℝ) (P Q : Homogeneous) (a : ℝ) :
    D F P (Q.scale a) = a * D F P Q := by
  dsimp only [D, dot, Homogeneous.scale]
  ring1

theorem D_comb (F : Form ℝ) (T P Q : Homogeneous) (a b : ℝ) :
    D F T (comb P Q a b) = a * D F T P + b * D F T Q := by
  dsimp only [D, dot, comb]
  ring1

set_option maxHeartbeats 1600000 in
/-- The binary cubic on a projective line. -/
theorem value_comb (F : Form ℝ) (P Q : Homogeneous) (a b : ℝ) :
    value F (comb P Q a b) = a^3 * value F P + a^2*b * D F P Q +
      a*b^2 * D F Q P + b^3 * value F Q := by
  dsimp only [value, D, dot, gradient, comb]
  ring1

set_option maxHeartbeats 1600000 in
theorem D_comb_left (F : Form ℝ) (P Q : Homogeneous) (a b : ℝ) :
    D F (comb P Q a b) P =
      3*a^2 * value F P + 2*a*b * D F P Q + b^2 * D F Q P := by
  dsimp only [value, D, dot, gradient, comb]
  ring1

theorem comb_flip (P Q : Homogeneous) (a b : ℝ) :
    comb P Q a b = comb Q P b a := by
  apply Homogeneous.ext <;> dsimp only [comb] <;> ring1

theorem D_comb_right (F : Form ℝ) (P Q : Homogeneous) (a b : ℝ) :
    D F (comb P Q a b) Q =
      3*b^2 * value F Q + 2*a*b * D F Q P + a^2 * D F P Q := by
  rw [comb_flip, D_comb_left]
  ring1

theorem Smooth.scale (h : Smooth F P) (ha : a ≠ 0) : Smooth F (P.scale a) := by
  obtain ⟨Q,hQ⟩ := h
  exact ⟨Q,by rw [D_scale]; exact mul_ne_zero (pow_ne_zero _ ha) hQ⟩

theorem D_lift (F : Form ℝ) (p q : Point) :
    D F (lift p) (lift q) = RealRows.direction F p q + 3 * F.value p.1 p.2 := by
  dsimp only [D, dot, gradient, lift, RealRows.direction, Form.dx, Form.dy, Form.value]
  ring1

theorem smooth_lift {p : Point} (hp : F.value p.1 p.2 = 0) :
    Smooth F (lift p) ↔ F.smooth p := by
  have hx : (gradient F (lift p)).x = F.dx p.1 p.2 := by
    dsimp only [gradient, lift, Form.dx]
    ring1
  have hy : (gradient F (lift p)).y = F.dy p.1 p.2 := by
    dsimp only [gradient, lift, Form.dy]
    ring1
  constructor
  · rintro ⟨Q,hQ⟩
    by_contra hn
    have hdx : F.dx p.1 p.2 = 0 := by_contra fun h => hn (Or.inl h)
    have hdy : F.dy p.1 p.2 = 0 := by_contra fun h => hn (Or.inr h)
    have hz := D_self F (lift p)
    rw [value_lift,hp,D,dot,hx,hy,hdx,hdy] at hz
    have hz' : (gradient F (lift p)).z = 0 := by simpa [lift] using hz
    exact hQ (by simp [D,dot,hx,hy,hdx,hdy,hz'])
  · rintro (h | h)
    · exact ⟨⟨1,0,0⟩,by simpa [D,dot,hx] using h⟩
    · exact ⟨⟨0,1,0⟩,by simpa [D,dot,hy] using h⟩

private theorem affine_direction (hl : F.noLine) (h : Independent P Q) (hz : P.z ≠ 0) :
    ∃ a b, value F (comb P Q a b) ≠ 0 := by
  let x := P.z⁻¹ * P.x
  let y := P.z⁻¹ * P.y
  let u := Q.x - Q.z*x
  let v := Q.y - Q.z*y
  have hu : u ≠ 0 ∨ v ≠ 0 := by
    by_cases ha : u = 0
    · refine Or.inr ?_
      intro hb
      apply h.ne_scaled (Q.z * P.z⁻¹)
      refine Homogeneous.ext ?_ ?_ ?_
      · simpa only [x,Homogeneous.scale,mul_assoc] using sub_eq_zero.mp ha
      · simpa only [y,Homogeneous.scale,mul_assoc] using sub_eq_zero.mp hb
      · dsimp only [Homogeneous.scale]
        rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    · exact Or.inl ha
  obtain ⟨s,hs⟩ := hl x y u v hu
  have he : comb P Q ((1-Q.z*s)*P.z⁻¹) s = lift (x+u*s,y+v*s) := by
    apply Homogeneous.ext
    · dsimp only [comb,lift,x,u]
      ring1
    · dsimp only [comb,lift,y,v]
      ring1
    · dsimp only [comb,lift]
      rw [mul_assoc,inv_mul_cancel₀ hz]
      ring1
  exact ⟨_,_,by rw [he,value_lift]; exact hs⟩

/-- Full degree excludes the whole line at infinity. The original
    no-line condition excludes every other projective line. -/
theorem no_projective_line (hf : F.full) (hl : F.noLine) (h : Independent P Q) :
    ∃ a b, value F (comb P Q a b) ≠ 0 := by
  by_cases hp : P.z = 0
  · by_cases hq : Q.z = 0
    · obtain ⟨t,ht⟩ := OrchardPlane.top_nonzero many_ordered hf
      have hd : det P Q ⟨t,1,0⟩ = 0 := by simp [det,hp,hq]
      obtain ⟨a,b,he⟩ := h.span hd
      exact ⟨a,b,by rw [← he,value_infinity]; exact ht⟩
    · obtain ⟨a,b,he⟩ := affine_direction hl h.symm hq
      exact ⟨b,a,by rw [comb_flip]; exact he⟩
  · exact affine_direction hl h hp

/-- The tangent covector condition determines a line through a
    smooth point, including at infinity. -/
theorem tangent_direction (hp : value F P = 0) (hv : P.Valid) (hs : Smooth F P) :
    ∃ Q, Independent P Q ∧ D F P Q = 0 := by
  obtain ⟨T,hT⟩ := hs
  have ht : Independent P T := by
    by_contra h
    obtain ⟨a,rfl⟩ := scaled_of_dependent hv h
    exact hT (by rw [D_scale_right,D_self,hp]; ring1)
  obtain ⟨Q,hQ⟩ := ht
  refine ⟨comb T Q (-D F P Q) (D F P T),⟨T,?_⟩,by rw [D_comb]; ring1⟩
  rw [det_cycle,det_comb,det_repeat,mul_zero,zero_add,det_flip Q T,det_cycle T Q P]
  exact mul_ne_zero hT (neg_ne_zero.mpr (by rw [det_cycle]; exact hQ))

theorem dot_det (L P Q R T : Homogeneous) :
    det P Q R * dot L T =
      det T Q R * dot L P + det P T R * dot L Q + det P Q T * dot L R := by
  dsimp only [det,dot]
  ring1

theorem tangent_det (hp : value F P = 0) (hs : Smooth F P)
    (hq : D F P Q = 0) (hr : D F P R = 0) : det P Q R = 0 := by
  obtain ⟨T,hT⟩ := hs
  have he := dot_det (gradient F P) P Q R T
  change det P Q R * D F P T =
    det T Q R * D F P P + det P T R * D F P Q + det P Q T * D F P R at he
  rw [D_self,hp,hq,hr] at he
  apply mul_right_cancel₀ hT
  rw [he]
  ring1

theorem secant_nonzero (hf : F.full) (hl : F.noLine) (h : Independent P Q)
    (hp : value F P = 0) (hq : value F Q = 0) : D F P Q ≠ 0 ∨ D F Q P ≠ 0 := by
  obtain ⟨a,b,ht⟩ := no_projective_line hf hl h
  by_cases hz : D F P Q = 0
  · refine Or.inr ?_
    intro hz'
    exact ht (by rw [value_comb,hp,hq,hz,hz']; ring1)
  · exact Or.inl hz

theorem tangent_nonzero (hf : F.full) (hl : F.noLine) (h : Independent P Q)
    (hp : value F P = 0) (hq : D F P Q = 0) : value F Q ≠ 0 ∨ D F Q P ≠ 0 := by
  by_cases hz : value F Q = 0
  · exact Or.inr ((secant_nonzero hf hl h hp hz).resolve_left (not_not.mpr hq))
  · exact Or.inl hz

theorem det_comb_comb (P Q T : Homogeneous) (a b c d : ℝ) :
    det (comb P Q a b) (comb P Q c d) T = (a*d-b*c)*det P Q T := by
  dsimp only [det, comb]
  ring1

theorem det_on_span (P Q : Homogeneous) (a b : ℝ) :
    det P Q (comb P Q a b) = 0 := by
  rw [← det_cycle,det_comb,det_repeat,det_repeat_outer]
  ring1

theorem comb_scale (P Q : Homogeneous) (a b c : ℝ) :
    (comb P Q a b).scale c = comb P Q (c*a) (c*b) := by
  apply Homogeneous.ext <;> dsimp only [comb,Homogeneous.scale] <;> ring1

@[simp] theorem comb_zero_right (P Q : Homogeneous) (a : ℝ) :
    comb P Q a 0 = P.scale a := by
  simp only [comb,Homogeneous.scale,zero_mul,add_zero]

@[simp] theorem comb_zero_left (P Q : Homogeneous) (b : ℝ) :
    comb P Q 0 b = Q.scale b := by
  simp only [comb,Homogeneous.scale,zero_mul,zero_add]

/-- Raw representative of the residual intersection with a secant. -/
def secant (F : Form ℝ) (P Q : Homogeneous) :=
  comb P Q (D F Q P) (-D F P Q)

/-- Raw representative of the residual intersection with the tangent
    at P, using any other representative U on that tangent. -/
def residual (F : Form ℝ) (P U : Homogeneous) :=
  comb P U (value F U) (-D F U P)

theorem secant_data (hf : F.full) (hl : F.noLine) (h : Independent P Q)
    (hp : value F P = 0) (hq : value F Q = 0) (hps : Smooth F P) (hqs : Smooth F Q) :
    (secant F P Q).Valid ∧ value F (secant F P Q) = 0 ∧ Smooth F (secant F P Q) := by
  have hn := secant_nonzero hf hl h hp hq
  refine ⟨h.comb_valid (hn.symm.imp id neg_ne_zero.mpr),?_,?_⟩
  · rw [secant,value_comb,hp,hq]
    ring1
  · by_cases h₁ : D F P Q = 0
    · rw [secant,h₁,neg_zero,comb_zero_right]
      exact hps.scale (hn.resolve_left (not_not.mpr h₁))
    by_cases h₂ : D F Q P = 0
    · rw [secant,h₂,comb_zero_left]
      exact hqs.scale (neg_ne_zero.mpr h₁)
    refine ⟨P,?_⟩
    rw [secant,D_comb_left,hp]
    convert neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h₁) h₂) using 1
    ring1

theorem residual_data (hf : F.full) (hl : F.noLine) (h : Independent P Q)
    (hp : value F P = 0) (hps : Smooth F P) (ht : D F P Q = 0) :
    (residual F P Q).Valid ∧ value F (residual F P Q) = 0 ∧
    Smooth F (residual F P Q) ∧ D F P (residual F P Q) = 0 := by
  have hn := tangent_nonzero hf hl h hp ht
  refine ⟨h.comb_valid (hn.imp id neg_ne_zero.mpr),?_,?_,?_⟩
  · rw [residual,value_comb,hp,ht]
    ring1
  · by_cases h₁ : D F Q P = 0
    · rw [residual,h₁,neg_zero,comb_zero_right]
      exact hps.scale (hn.resolve_right (not_not.mpr h₁))
    refine ⟨P,?_⟩
    rw [residual,D_comb_left,hp,ht]
    convert pow_ne_zero 3 h₁ using 1
    ring1
  · rw [residual,D_comb,D_self,hp,ht]
    ring1

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Independent.span
#print axioms Orchard.ProjectiveCubic.normal_unique
#print axioms Orchard.ProjectiveCubic.exists_normal
#print axioms Orchard.ProjectiveCubic.value_comb
#print axioms Orchard.ProjectiveCubic.D_comb_left
#print axioms Orchard.ProjectiveCubic.smooth_lift
#print axioms Orchard.ProjectiveCubic.no_projective_line
#print axioms Orchard.ProjectiveCubic.tangent_direction
#print axioms Orchard.ProjectiveCubic.tangent_det
#print axioms Orchard.ProjectiveCubic.secant_data
#print axioms Orchard.ProjectiveCubic.residual_data
