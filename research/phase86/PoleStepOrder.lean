import research.phase86.PoleStepProject
/-! Reading the actual axial order by projecting the whole set of axial
labels to an observer's direction line. Extra columns are allowed. -/
open Finset
namespace OrchardAudit86.PoleStep

theorem maps_diff {f : M} {x y u v : ℝ}
    (hx : Maps f x u) (hy : Maps f y v) :
    (u-v) * ((f.c*x+f.d)*(f.c*y+f.d)) = (f.a*f.d-f.b*f.c)*(x-y) := by
  unfold Maps at hx hy
  linear_combination (f.c*x+f.d)*hy - (f.c*y+f.d)*hx

theorem maps_gap {f : M} {x y z u v w : ℝ}
    (hx : Maps f x u) (hy : Maps f y v) (hz : Maps f z w) :
    (f.a*f.d-f.b*f.c)^2 * ((z-x)*(z-y)) =
    ((w-u)*(w-v)) * ((f.c*x+f.d)*(f.c*y+f.d)) * (f.c*z+f.d)^2 := by
  calc
    _ = ((f.a*f.d-f.b*f.c)*(z-x)) * ((f.a*f.d-f.b*f.c)*(z-y)) := by ring
    _ = _ := by rw [← maps_diff hz hx, ← maps_diff hz hy]; ring

/-- Every axial label is projected, but the direction set may include
additional labels. This is only a pullback of adjacency. -/
def Covers (f : M) (X Y : Finset ℝ) : Prop :=
  ∀ x ∈ X, ∃ u ∈ Y, Maps f x u

theorem order_pullback {f : M} {X Y : Finset ℝ} (cov : Covers f X Y)
    {x y u v : ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hu : Maps f x u) (hv : Maps f y v) (gap : Neighbors Y u v) :
    Neighbors X x y := by
  have ne : x ≠ y := by
    intro he
    have h := maps_diff hu hv
    rw [he,sub_self,mul_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr gap.2.2.1)
      (mul_ne_zero (finite_denom hv) (finite_denom hv))) h
  refine ⟨hx,hy,ne,?_⟩
  have hp := sq_pos_of_ne_zero f.det
  let a := (f.c*x+f.d)*(f.c*y+f.d)
  have h₁ (h : ∀ w ∈ Y, 0 ≤ (w-u)*(w-v)*a) : ∀ z ∈ X, 0 ≤ (z-x)*(z-y) := by
    intro z hz
    obtain ⟨w,hw,hm⟩ := cov z hz
    apply nonneg_of_mul_nonneg_right _ hp
    rw [maps_gap hu hv hm]
    exact mul_nonneg (h w hw) (sq_nonneg _)
  have h₂ (h : ∀ w ∈ Y, (w-u)*(w-v)*a ≤ 0) : ∀ z ∈ X, (z-x)*(z-y) ≤ 0 := by
    intro z hz
    obtain ⟨w,hw,hm⟩ := cov z hz
    apply nonpos_of_mul_nonpos_right _ hp
    rw [maps_gap hu hv hm]
    exact mul_nonpos_of_nonpos_of_nonneg (h w hw) (sq_nonneg _)
  rcases gap.2.2.2 with h|h <;> rcases le_total 0 a with ha|ha
  · exact .inl (h₁ fun w hw => mul_nonneg (h w hw) ha)
  · exact .inr (h₂ fun w hw => mul_nonpos_of_nonneg_of_nonpos (h w hw) ha)
  · exact .inr (h₂ fun w hw => mul_nonpos_of_nonpos_of_nonneg (h w hw) ha)
  · exact .inl (h₁ fun w hw => mul_nonneg_of_nonpos_of_nonpos (h w hw) ha)

/-- Data of four consecutive angular gaps seen from an off-axis observer,
before any axis-order statement is available. -/
structure ProjectedWindow (X : Finset ℝ) (p : ℝ) where
  Y : Finset ℝ
  f : M
  full : Covers f X Y
  l₂ : ℝ
  l : ℝ
  r : ℝ
  r₂ : ℝ
  p' : ℝ
  win : Window Y p'
  m₁ : l₂ ∈ X
  m₂ : l ∈ X
  m₃ : p ∈ X
  m₄ : r ∈ X
  m₅ : r₂ ∈ X
  e₁ : Maps f l₂ win.l₂
  e₂ : Maps f l win.l
  e₃ : Maps f p p'
  e₄ : Maps f r win.r
  e₅ : Maps f r₂ win.r₂

theorem input_ne {f : M} {x y u v : ℝ} (h : Maps f x u) (h' : Maps f y v)
    (ne : u ≠ v) : x ≠ y := by
  intro e
  have h₁ := maps_diff h h'
  rw [e,sub_self,mul_zero] at h₁
  exact (mul_ne_zero (sub_ne_zero.mpr ne)
    (mul_ne_zero (finite_denom h') (finite_denom h'))) h₁

def ProjectedWindow.axis {X : Finset ℝ} {p : ℝ} (w : ProjectedWindow X p) :
    Window X p where
  l₂ := w.l₂
  l := w.l
  r := w.r
  r₂ := w.r₂
  e₁ := order_pullback w.full w.m₁ w.m₂ w.e₁ w.e₂ w.win.e₁
  e₂ := order_pullback w.full w.m₂ w.m₃ w.e₂ w.e₃ w.win.e₂
  e₃ := order_pullback w.full w.m₃ w.m₄ w.e₃ w.e₄ w.win.e₃
  e₄ := order_pullback w.full w.m₄ w.m₅ w.e₄ w.e₅ w.win.e₄
  lback := input_ne w.e₁ w.e₃ w.win.lback
  turn := input_ne w.e₂ w.e₄ w.win.turn
  rback := input_ne w.e₅ w.e₃ w.win.rback

theorem projected_poles {X : Finset ℝ} {p : ℝ} (P Q : Projection)
    (w v : ProjectedWindow X p) (hw : P.Observed w.axis) (hv : Q.Observed v.axis) :
    (P.poleQ = Q.poleQ ∧ P.poleR = Q.poleR) ∨
    (P.poleQ = Q.poleR ∧ P.poleR = Q.poleQ) :=
  P.same_pair Q hw hv

#print axioms maps_diff
#print axioms maps_gap
#print axioms order_pullback
#print axioms input_ne
#print axioms ProjectedWindow.axis
#print axioms projected_poles
end OrchardAudit86.PoleStep
