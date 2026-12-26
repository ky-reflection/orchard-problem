import research.phase86.PoleStep
import Mathlib.Tactic.LinearCombination

/-! Three affine images determine the complete projective step on an axis.
Poles may be at the affine cut, represented by none. -/
open Finset
namespace OrchardAudit86.PoleStep

structure M where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a*d-b*c ≠ 0

def Maps (f : M) (x y : ℝ) := f.a*x+f.b = y*(f.c*x+f.d)
def Fixed (f : M) : Option ℝ → Prop
  | none => f.c = 0
  | some x => Maps f x x

def inverse (f : M) : M where
  a := f.d
  b := -f.b
  c := -f.c
  d := f.a
  det := by simpa [mul_comm] using f.det

def Runs {X : Finset ℝ} {p : ℝ} (f : M) (w : Window X p) :=
  Maps f w.l₂ w.l ∧ Maps f w.l p ∧ Maps f p w.r ∧ Maps f w.r w.r₂

theorem inverse_maps (f : M) (x y : ℝ) : Maps (inverse f) y x ↔ Maps f x y := by
  simp only [Maps, inverse]
  constructor <;> intro h <;> linear_combination -h

theorem inverse_fixed (f : M) (p : Option ℝ) :
    Fixed (inverse f) p ↔ Fixed f p := by
  cases p with
  | none => simp [Fixed,inverse]
  | some x => exact inverse_maps _ _ _

theorem reverse_runs {X : Finset ℝ} {p : ℝ} (f : M) (w : Window X p)
    (h : Runs f w) : Runs (inverse f) w.rev :=
  ⟨(inverse_maps _ _ _).mpr h.2.2.2, (inverse_maps _ _ _).mpr h.2.2.1,
   (inverse_maps _ _ _).mpr h.2.1, (inverse_maps _ _ _).mpr h.1⟩

theorem no_base (f : M) (t : ℝ) (h : f.c*t+f.d = 0) : f.a*t+f.b ≠ 0 := by
  intro hh
  apply f.det
  linear_combination f.a*h - f.c*hh

theorem finite_denom {f : M} {x y : ℝ} (h : Maps f x y) : f.c*x+f.d ≠ 0 := by
  intro hz
  exact no_base f x hz (by rw [h,hz,mul_zero])

theorem quadratic_zero (A B C x y z : ℝ)
    (h : A*x^2+B*x+C = 0) (i : A*y^2+B*y+C = 0) (j : A*z^2+B*z+C = 0)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : A*(x+y)+B = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(A*(x+y)+B) = 0 by linear_combination h-i)).resolve_left
    exact sub_ne_zero.mpr hxy
  have h₂ : A*(y+z)+B = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*(A*(y+z)+B) = 0 by linear_combination i-j)).resolve_left
    exact sub_ne_zero.mpr hyz
  have ha := (mul_eq_zero.mp (show A*(x-z) = 0 by linear_combination h₁-h₂)).resolve_right
    (sub_ne_zero.mpr hxz)
  have hb : B = 0 := by simpa [ha] using h₁
  exact ⟨ha,hb,by simpa [ha,hb] using h⟩

def Same (f g : M) : Prop :=
  f.a*g.c-g.a*f.c = 0 ∧
  ∀ t : ℝ, (f.a*t+f.b)*(g.c*t+g.d) = (g.a*t+g.b)*(f.c*t+f.d)

theorem three_images {f g : M} {x y z X Y Z : ℝ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (fx : Maps f x X) (fy : Maps f y Y) (fz : Maps f z Z)
    (gx : Maps g x X) (gy : Maps g y Y) (gz : Maps g z Z) : Same f g := by
  let A := f.a*g.c-g.a*f.c
  let B := f.a*g.d+f.b*g.c-g.a*f.d-g.b*f.c
  let C := f.b*g.d-g.b*f.d
  have h (t u : ℝ) (hf : Maps f t u) (hg : Maps g t u) : A*t^2+B*t+C = 0 := by
    unfold A B C
    unfold Maps at hf hg
    linear_combination (g.c*t+g.d)*hf - (f.c*t+f.d)*hg
  obtain ⟨ha,hb,hc⟩ := quadratic_zero A B C x y z (h _ _ fx gx) (h _ _ fy gy)
    (h _ _ fz gz) hxy hyz hxz
  refine ⟨ha,fun t => ?_⟩
  dsimp only [A,B,C] at ha hb hc
  linear_combination t^2 * ha + t * hb + hc

theorem Same.symm {f g : M} (h : Same f g) : Same g f :=
  ⟨by linarith only [h.1],fun t => (h.2 t).symm⟩

theorem Same.transfer {f g : M} (h : Same f g) (p : Option ℝ) :
    Fixed f p → Fixed g p := by
  cases p with
  | none =>
    intro he
    change f.c = 0 at he
    change g.c = 0
    have ha : f.a ≠ 0 := fun e => f.det (by simp [e,he])
    exact (mul_eq_zero.mp (by simpa [he] using h.1 : f.a*g.c = 0)).resolve_left ha
  | some x =>
    intro he
    change Maps f x x at he
    change Maps g x x
    apply mul_right_cancel₀ (finite_denom he)
    unfold Maps at he
    linear_combination (g.c*x+g.d)*he - h.2 x

theorem Same.fixed {f g : M} (h : Same f g) (p : Option ℝ) :
    Fixed f p ↔ Fixed g p := ⟨h.transfer p,h.symm.transfer p⟩

theorem aligned_same {X : Finset ℝ} {p : ℝ} {f g : M} {u v : Window X p}
    (hf : Runs f u) (hg : Runs g v) (hl : v.l = u.l) : Same f g := by
  obtain ⟨h₁,h₂,_⟩ := u.align v hl
  rw [Runs,h₁,hl,h₂] at hg
  exact three_images u.e₁.2.2.1 u.e₂.2.2.1 u.lback hf.1 hf.2.1 hf.2.2.1
    hg.1 hg.2.1 hg.2.2.1

theorem unique_step {X : Finset ℝ} {p : ℝ} {f g : M} {u v : Window X p}
    (hf : Runs f u) (hg : Runs g v) : Same f g ∨ Same (inverse f) g := by
  rcases u.align_or_reverse v with h|h
  · exact .inl (aligned_same hf hg h)
  · exact .inr (aligned_same (reverse_runs _ _ hf) hg h)

theorem pole_unique {X : Finset ℝ} {p : ℝ} {f g : M} {u v : Window X p}
    (hf : Runs f u) (hg : Runs g v) (q : Option ℝ) : Fixed f q ↔ Fixed g q := by
  rcases unique_step hf hg with h|h
  · exact h.fixed q
  · exact (inverse_fixed f q).symm.trans (h.fixed q)

#print axioms inverse_maps
#print axioms inverse_fixed
#print axioms reverse_runs
#print axioms no_base
#print axioms finite_denom
#print axioms quadratic_zero
#print axioms three_images
#print axioms Same.symm
#print axioms Same.transfer
#print axioms Same.fixed
#print axioms aligned_same
#print axioms unique_step
#print axioms pole_unique
end OrchardAudit86.PoleStep
