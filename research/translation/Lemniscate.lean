import Orchard.RestoreUpper
import Mathlib.Tactic.FieldSimp

/-!
An elementary real addition law on y² = x³ - x. The parameter pair
(s,a), a²+s⁴=1, represents [s:a:s³]. The law is used only on the arc
from the origin at infinity to [1:0:1].
-/
noncomputable section
open scoped Classical
namespace Orchard.RealRows.Lemniscate
open ProjectiveCubic Homogeneous

def eqn : OrchardPlane.Form ℝ := ⟨1,0,0,0,0,0,-1,-1,0,0⟩

theorem free : eqn.noLine := by
  intro x y a b hn
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  unfold OrchardPlane.Form.value eqn at h₀ h₁ h₂ h₃
  dsimp only at h₀ h₁ h₂ h₃
  have ha : a^3 = 0 := by linear_combination (h₃ - 3*h₂ + 3*h₁ - h₀) / 6
  have h' := eq_zero_of_pow_eq_zero ha
  subst a
  have hb : b^2 = 0 := by linear_combination (-h₂ + 2*h₁ - h₀) / 2
  exact (hn.resolve_left (not_not.mpr rfl)) (eq_zero_of_pow_eq_zero hb)

def curve : Curve := ⟨eqn,Or.inl one_ne_zero,free⟩

def vec (s a : ℝ) : Homogeneous := ⟨s,a,s^3⟩

def X (s a t b : ℝ) := (s*b+t*a)/(1+s^2*t^2)
def Y (s a t b : ℝ) := (a*b*(1-s^2*t^2)-2*s*t*(s^2+t^2))/(1+s^2*t^2)^2

theorem denom (s t : ℝ) : 0 < 1+s^2*t^2 := by positivity

variable {s a t b : ℝ}

set_option maxHeartbeats 1000000 in
theorem invariant (ha : a^2 + s^4 = 1) (hb : b^2 + t^4 = 1) :
    (Y s a t b)^2 + (X s a t b)^4 = 1 := by
  have hd := (denom s t).ne'
  unfold X Y
  field_simp
  linear_combination
    (4*s*t^3*a*b + 4*s^2*t^2*b^2 - s^4*t^4 + s^4*t^4*b^2 + b^2 + t^4*a^2 + t^4) * ha +
    (4*s^2*t^2 + 4*s^3*t*a*b + s^4*b^2 - 4*s^6*t^2 - s^8*t^4 + 1) * hb

set_option maxHeartbeats 1000000 in
theorem chord_zero (ha : a^2 + s^4 = 1) (hb : b^2 + t^4 = 1) :
    det (vec s a) (vec t b) (vec (X s a t b) (-(Y s a t b))) = 0 := by
  have hd := (denom s t).ne'
  unfold X Y
  dsimp only [det,vec]
  field_simp
  linear_combination
    (- 2*s*t^3*a*b + 2*s^2*t^6 + s^4*t^4 + s^4*t^8 - t^4*a^2) * ha +
    (2*s^3*t*a*b + s^4*b^2 - s^4*t^4 - 2*s^6*t^2 - s^8*t^4) * hb

theorem tangent_zero (ha : a^2 + s^4 = 1) :
    D curve.F (vec s a) (vec (X s a s a) (-(Y s a s a))) = 0 := by
  have hd := (denom s s).ne'
  dsimp only [D,dot,gradient,curve,eqn,vec,X,Y]
  field_simp
  linear_combination (- 6*s^3*a - 8*s^3*a^3 - 8*s^7*a - 2*s^11*a) * ha

def O : Pt curve where
  rep := ⟨0,1,0⟩
  normal := .inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  zero := by norm_num [value,curve,eqn]
  smooth := ⟨⟨0,0,1⟩,by norm_num [D,dot,gradient,curve,eqn]⟩

def T : Pt curve where
  rep := ⟨1,0,1⟩
  normal := .inl rfl
  zero := by norm_num [value,curve,eqn]
  smooth := ⟨⟨1,0,0⟩,by norm_num [D,dot,gradient,curve,eqn]⟩

def R : Pt curve where
  rep := ⟨0,0,1⟩
  normal := .inl rfl
  zero := by norm_num [value,curve,eqn]
  smooth := ⟨⟨1,0,0⟩,by norm_num [D,dot,gradient,curve,eqn]⟩

scoped instance group : AddCommGroup (Pt curve) := asGroup O (medial curve)

theorem flex : star O O = O := by
  apply star_flex_iff.mpr
  intro p h
  have hz : p.rep.z = 0 := by simpa [D,dot,gradient,O,curve,eqn] using h
  have hx : p.rep.x = 0 := by
    have h₀ := p.zero
    simp [value,curve,eqn,hz] at h₀
    exact h₀
  have hy : p.rep.y = 1 := by
    have h₀ := p.normal
    simp [Normal,hx,hz] at h₀
    exact h₀
  exact Pt.ext (Homogeneous.ext hx.symm hy.symm hz.symm)

theorem star_neg (p q : Pt curve) : star p q = -(p+q) := by
  have h := completion O (medial curve) p q
  rw [flex] at h
  exact h.symm.trans (zero_sub _)

theorem T_ne : T ≠ (0 : Pt curve) := by
  intro h
  exact one_ne_zero (congrArg (fun p : Pt curve => p.rep.z) h : (1:ℝ) = 0)

theorem R_ne : R ≠ (0 : Pt curve) := by
  intro h
  exact one_ne_zero (congrArg (fun p : Pt curve => p.rep.z) h : (1:ℝ) = 0)

theorem RT : R ≠ T := by
  intro h
  exact zero_ne_one (congrArg (fun p : Pt curve => p.rep.x) h : (0:ℝ) = 1)

theorem T_two : (2:ℕ) • T = 0 := by
  have h : star T T = O := (star_tangent_iff T_ne).mpr (by
    change D curve.F T.rep O.rep = 0
    norm_num [D,dot,gradient,T,O,curve,eqn])
  rw [star_neg] at h
  exact (two_nsmul T).trans (neg_eq_zero.mp h)

theorem R_two : (2:ℕ) • R = 0 := by
  have h : star R R = O := (star_tangent_iff R_ne).mpr (by
    change D curve.F R.rep O.rep = 0
    norm_num [D,dot,gradient,R,O,curve,eqn])
  rw [star_neg] at h
  exact (two_nsmul R).trans (neg_eq_zero.mp h)

def At (p : Pt curve) (s a : ℝ) := ∃ l : ℝ, 0 < l ∧ p.rep = (vec s a).scale l

theorem at_T : At T 1 0 := ⟨1,one_pos,by norm_num [T,vec,scale]⟩

theorem exists_at (hs : 0 < s) (ha : a^2+s^4 = 1) : ∃ p, At p s a := by
  have hz : value curve.F (vec s a) = 0 := by
    dsimp only [value,curve,eqn,vec]
    linear_combination -s^3 * ha
  have hsm : Smooth curve.F (vec s a) := by
    have hle : s^4 ≤ 1 := by nlinarith [sq_nonneg a]
    refine ⟨⟨1,0,0⟩,?_⟩
    dsimp only [D,dot,gradient,curve,eqn,vec]
    have := mul_pos (sq_pos_of_pos hs) (show 0 < 3-s^4 by linarith)
    linarith
  obtain ⟨p,l,hl,he⟩ := point_exists curve (.inl hs.ne' : (vec s a).Valid) hz hsm
  have hnorm := p.normal
  rw [he] at hnorm
  have hz' : l*s^3 = 1 := hnorm.resolve_right (fun h => mul_ne_zero hl
    (pow_ne_zero 3 hs.ne') h.1)
  exact ⟨p,l,pos_of_mul_pos_left (show 0 < l*s^3 by rw [hz']; exact one_pos) (by positivity),he⟩

namespace At
variable {p q : Pt curve}

theorem ne_zero (hp : At p s a) (hs : 0 < s) : p ≠ 0 := by
  obtain ⟨l,hl,he⟩ := hp
  intro h
  rw [h] at he
  exact (mul_pos hl hs).ne (congrArg Homogeneous.x he : (0:ℝ) = l*s)

theorem unique (hp : At p s a) (hq : At q s a) : p = q := by
  obtain ⟨l,hl,he⟩ := hp
  obtain ⟨r,hr,hf⟩ := hq
  apply Pt.eq_of_scale (a := r/l)
  rw [he,hf]
  apply Homogeneous.ext <;> simp only [scale] <;> field_simp

theorem coords (hp : At p s a) (hq : At p t b) (hs : 0 < s) (ht : 0 < t) :
    s = t ∧ a = b := by
  obtain ⟨l,hl,he⟩ := hp
  obtain ⟨r,hr,hf⟩ := hq
  have h := he.symm.trans hf
  have h₁ : l*s = r*t := congrArg Homogeneous.x h
  have h₂ : l*s^3 = r*t^3 := congrArg Homogeneous.z h
  have h₃ : l*a = r*b := congrArg Homogeneous.y h
  have h₄ : s^2 = t^2 := by
    apply mul_left_cancel₀ (mul_pos hl hs).ne'
    linear_combination h₂ - t^2 * h₁
  have hst : s = t := by nlinarith
  subst t
  obtain rfl := mul_right_cancel₀ hs.ne' h₁
  exact ⟨rfl,mul_left_cancel₀ hl.ne' h₃⟩

theorem opposite (hp : At p s a) (hq : At q s (-a)) (hs : 0 < s) :
    q = -p := by
  have h : star p q = O := by
    by_cases he : p = q
    · subst q
      have ha : a = 0 := by linarith [(hp.coords hq hs hs).2]
      subst a
      apply (star_tangent_iff (hp.ne_zero hs)).mpr
      obtain ⟨l,_,hl⟩ := hp
      change D curve.F p.rep O.rep = 0
      rw [hl,D_scale]
      norm_num [D,dot,gradient,curve,eqn,vec,O]
    apply (star_collinear he (hp.ne_zero hs) (hq.ne_zero hs)).mpr
    obtain ⟨l,_,hl⟩ := hp
    obtain ⟨r,_,hr⟩ := hq
    change det p.rep q.rep O.rep = 0
    rw [hl,hr,det_scale_left,det_cycle,det_scale_left]
    dsimp only [det,vec,O]
    ring
  rw [star_neg] at h
  exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h)

end At

#print axioms flex
#print axioms exists_at

theorem add_at {p q : Pt curve} (hp : At p s a) (hq : At q t b)
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h₁ : a^2+s^4 = 1) (h₂ : b^2+t^4 = 1) (hy : 0 ≤ Y s a t b) :
    At (p+q) (X s a t b) (Y s a t b) := by
  have hx : 0 < X s a t b := by unfold X; positivity
  obtain ⟨r,hr⟩ := exists_at hx (invariant h₁ h₂)
  obtain ⟨v,hv⟩ := exists_at hx (show (-Y s a t b)^2 + (X s a t b)^4 = 1 by
    rw [neg_sq,invariant h₁ h₂])
  have hpr : p ≠ v := by
    intro he
    subst v
    linarith [(hp.coords hv hs hx).2]
  have hqr : q ≠ v := by
    intro he
    subst v
    linarith [(hq.coords hv ht hx).2]
  have he : star p q = v := by
    by_cases he : p = q
    · subst q
      obtain ⟨rfl,rfl⟩ := hp.coords hq hs ht
      apply (star_tangent_iff hpr).mpr
      obtain ⟨l,_,hl⟩ := hp
      obtain ⟨k,_,hk⟩ := hv
      rw [hl,hk,D_scale,D_scale_right,tangent_zero h₁,mul_zero,mul_zero]
    apply (star_collinear he hpr hqr).mpr
    obtain ⟨l,_,hl⟩ := hp
    obtain ⟨k,_,hk⟩ := hq
    obtain ⟨m,_,hm⟩ := hv
    rw [hl,hk,hm,det_scale_left,det_scale_right,det_cycle,det_scale_left,← det_cycle,
      chord_zero h₁ h₂,mul_zero,mul_zero,mul_zero]
  rw [star_neg,hr.opposite hv hx,neg_inj] at he
  rwa [he]

#print axioms add_at
end Orchard.RealRows.Lemniscate
