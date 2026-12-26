import research.phase86.PoleStepMatrix
/-! Two perspectivities from actual line incidences. Choose P at infinity;
(t:1:0) is the tested axis label. Its two projection centers and the common
partner on R are affine points because none lies on P. The single extra cut
(1:0:0) can be chosen away from the finitely many tested labels. -/
open Finset
namespace OrchardAudit86.PoleStep
noncomputable section
abbrev Aff := ℝ × ℝ

/-- Coordinates of C,D on the partner axis Q, with R given by
l*x+m*y+n=0. Neither center lies on R. -/
structure Projection where
  C : Aff
  D : Aff
  l : ℝ
  m : ℝ
  n : ℝ
  axis : l ≠ 0 ∨ m ≠ 0
  diff : D.1 ≠ C.1 ∨ D.2 ≠ C.2
  centerC : l*C.1 + m*C.2 + n ≠ 0
  centerD : l*D.1 + m*D.2 + n ≠ 0

def pole (a b : ℝ) : Option ℝ := if b = 0 then none else some (a/b)

theorem pole_none (a b : ℝ) : none = pole a b ↔ b = 0 := by
  by_cases h : b = 0 <;> simp [pole,h]

theorem pole_some {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (t : ℝ) :
    some t = pole a b ↔ a-t*b = 0 := by
  by_cases hb : b = 0
  · simp [pole,hb,h.resolve_right (not_not.mpr hb)]
  · rw [pole]
    split
    · contradiction
    rw [Option.some.injEq, eq_div_iff hb, sub_eq_zero, eq_comm]

namespace Projection
variable (P : Projection)

def K := P.l*P.C.1 + P.m*P.C.2 + P.n
def dx := P.D.1-P.C.1
def dy := P.D.2-P.C.2
def poleQ := pole P.dx P.dy
def poleR := pole (-P.m) P.l

def matrix : M where
  a := P.K + P.dx * P.l
  b := P.dx * P.m
  c := P.dy * P.l
  d := P.K + P.dy * P.m
  det := by
    have h := mul_ne_zero P.centerC P.centerD
    convert h using 1
    unfold K dx dy
    ring

/-- The two collinearities through the same label w and w ∈ R. -/
def via (x y : ℝ) : Prop :=
  ∃ w : Aff, P.l*w.1 + P.m*w.2 + P.n = 0 ∧
    w.1-P.C.1 = x*(w.2-P.C.2) ∧ w.1-P.D.1 = y*(w.2-P.D.2)

theorem maps_of_via {x y : ℝ} (h : P.via x y) : Maps P.matrix x y := by
  obtain ⟨w,hr,hx,hy⟩ := h
  have h₁ : P.dx-y*P.dy = (x-y)*(w.2-P.C.2) := by
    unfold dx dy
    linear_combination hx - hy
  have h₂ : P.K + (P.l*x+P.m)*(w.2-P.C.2) = 0 := by
    unfold K
    linear_combination hr - P.l*hx
  simp only [Maps,matrix]
  linear_combination (P.l*x+P.m)*h₁ + (x-y)*h₂

theorem fixed_iff (t : Option ℝ) :
    Fixed P.matrix t ↔ t = P.poleQ ∨ t = P.poleR := by
  have hQ : P.dx ≠ 0 ∨ P.dy ≠ 0 :=
    P.diff.imp (fun h => sub_ne_zero.mpr h) (fun h => sub_ne_zero.mpr h)
  have hR : -P.m ≠ 0 ∨ P.l ≠ 0 := P.axis.symm.imp_left neg_ne_zero.mpr
  cases t with
  | none =>
    rw [poleQ,poleR,pole_none,pole_none]
    exact mul_eq_zero
  | some t =>
    rw [poleQ,poleR,pole_some hQ,pole_some hR,← mul_eq_zero]
    simp only [Fixed,Maps,matrix]
    constructor <;> intro h <;> linear_combination -h

theorem poles_coincide :
    P.poleQ = P.poleR ↔ P.l*P.dx+P.m*P.dy = 0 := by
  have hR : -P.m ≠ 0 ∨ P.l ≠ 0 := P.axis.symm.imp_left neg_ne_zero.mpr
  by_cases h : P.dy = 0
  · have hx : P.dx ≠ 0 := by
      rcases P.diff with d|d
      · exact sub_ne_zero.mpr d
      · exact (sub_ne_zero.mpr d h).elim
    have he : P.poleQ = none := (pole_none _ _).mpr h |>.symm
    rw [he,poleR,pole_none,h]
    simp [hx]
  · have he : P.poleQ = some (P.dx/P.dy) := by simp [poleQ,pole,h]
    rw [he,poleR,pole_some hR]
    field_simp
    constructor <;> intro hh <;> linear_combination -hh

def Observed {X : Finset ℝ} {p : ℝ} (w : Window X p) :=
  P.via w.l₂ w.l ∧ P.via w.l p ∧ P.via p w.r ∧ P.via w.r w.r₂

variable {X : Finset ℝ} {p : ℝ}
theorem runs {w : Window X p} (h : P.Observed w) : Runs P.matrix w :=
  ⟨P.maps_of_via h.1,P.maps_of_via h.2.1,P.maps_of_via h.2.2.1,P.maps_of_via h.2.2.2⟩

theorem observed_poles (Q : Projection) {w v : Window X p}
    (hw : P.Observed w) (hv : Q.Observed v) (t : Option ℝ) :
    (t = P.poleQ ∨ t = P.poleR) ↔ (t = Q.poleQ ∨ t = Q.poleR) := by
  rw [← P.fixed_iff, ← Q.fixed_iff]
  exact pole_unique (P.runs hw) (Q.runs hv) t

theorem same_pair (Q : Projection) {w v : Window X p}
    (hw : P.Observed w) (hv : Q.Observed v) :
    (P.poleQ = Q.poleQ ∧ P.poleR = Q.poleR) ∨
    (P.poleQ = Q.poleR ∧ P.poleR = Q.poleQ) := by
  have h := P.observed_poles Q hw hv
  have h₀ := (h P.poleQ).mp (.inl rfl)
  have h₁ := (h P.poleR).mp (.inr rfl)
  have h₂ := (h Q.poleQ).mpr (.inl rfl)
  have h₃ := (h Q.poleR).mpr (.inr rfl)
  grind

theorem type_locked (Q : Projection) {w v : Window X p}
    (hw : P.Observed w) (hv : Q.Observed v) :
    P.l*P.dx+P.m*P.dy = 0 ↔ Q.l*Q.dx+Q.m*Q.dy = 0 := by
  rw [← P.poles_coincide,← Q.poles_coincide]
  rcases P.same_pair Q hw hv with h | h <;> rw [h.1,h.2]
  exact eq_comm

end Projection
#print axioms pole_none
#print axioms pole_some
#print axioms Projection.maps_of_via
#print axioms Projection.fixed_iff
#print axioms Projection.poles_coincide
#print axioms Projection.runs
#print axioms Projection.observed_poles
#print axioms Projection.same_pair
#print axioms Projection.type_locked
end
end OrchardAudit86.PoleStep
