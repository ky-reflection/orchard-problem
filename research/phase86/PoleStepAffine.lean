import research.phase86.PoleStepOrder
import research.phase86.GPPhysical

/-! Fixed-pole calculation in the same affine chart as the physical GP
sweep. A physical axis L is represented by the equation m*L₁+b=L₂ on
actual point labels (m,b). -/
open Finset Orchard
namespace OrchardAudit86.GP.Local
open PoleStep
open scoped Classical
noncomputable section

/-- Moving the tested axis L to infinity. The homogeneous coordinates
are [m:1:m*L₁+b-L₂]. -/
def height (L p : Point) := p.1*L.1+p.2-L.2
def send (L p : Point) : Aff := (p.1/height L p,1/height L p)

theorem height_ne {L p : Point} (h : ¬onAxis p L) : height L p ≠ 0 :=
  sub_ne_zero.mpr h

theorem height_zero {L p : Point} (h : onAxis p L) : height L p = 0 :=
  sub_eq_zero.mpr h

theorem send_inj {L p q : Point} (hp : ¬ onAxis p L) (hq : ¬ onAxis q L)
    (h : send L p = send L q) : p = q := by
  have ep := height_ne hp
  have eq := height_ne hq
  simp only [send,Prod.mk.injEq] at h
  have he : height L p = height L q := by
    have hc := (div_eq_div_iff ep eq).mp h.2
    simpa using hc.symm
  have h₁ : p.1 = q.1 := by
    have hh := (div_eq_div_iff ep eq).mp h.1
    rw [he] at hh
    exact mul_right_cancel₀ eq hh
  unfold height at he
  rw [h₁] at he
  exact Prod.ext h₁ (by linarith)

theorem axis_change {L p : Point} (hp : ¬onAxis p L) (K : Point) :
    (K.1-L.1)*(send L p).1+(L.2-K.2)*(send L p).2+1 = 0 ↔ onAxis p K := by
  have h := height_ne hp
  unfold onAxis
  simp only [send]
  field_simp
  unfold height
  constructor <;> intro he <;> linarith only [he]

theorem collinear_change {L p c w : Point} (hp : onAxis p L)
    (hc : ¬onAxis c L) (hw : ¬onAxis w L) (h : w ∈ line p c) :
    (send L w).1 - (send L c).1 =
      p.1*((send L w).2 - (send L c).2) := by
  have h₁ := height_ne hc
  have h₂ := height_ne hw
  simp only [send]
  field_simp
  rw [mem_line,Collinear] at h
  unfold onAxis at hp
  unfold height
  rw [← hp]
  first | linear_combination h | linear_combination -h

theorem nonparallel {L K p : Point} (h : L ≠ K)
    (hp : onAxis p L) (hq : onAxis p K) : K.1-L.1 ≠ 0 := by
  intro he
  have e := sub_eq_zero.mp he
  unfold onAxis at *
  rw [e] at hq
  exact h (Prod.ext e.symm (hp.symm.trans hq))

theorem meet_read {L K p : Point} (hp : onAxis p L) (hq : onAxis p K) :
    (K.1-L.1)*p.1+(L.2-K.2) = 0 := by
  unfold onAxis at hp hq
  linear_combination hq - hp

/-- P,Q in this definition are physical corner points, X,Y,Z are axes.
Only the two actual projection centers C,D are used to construct the
projectivity. -/
structure Pair (X Y Z P Q : Point) where
  C : Point
  D : Point
  ne : D ≠ C
  cy : onAxis C Y
  dy : onAxis D Y
  cx : ¬onAxis C X
  dx : ¬onAxis D X
  cz : ¬onAxis C Z
  dz : ¬onAxis D Z
  xz : X ≠ Z
  px : onAxis P X
  py : onAxis P Y
  qx : onAxis Q X
  qz : onAxis Q Z

namespace Pair
variable {X Y Z P Q : Point} (k : Pair X Y Z P Q)

def proj : Projection where
  C := send X k.C
  D := send X k.D
  l := Z.1-X.1
  m := X.2-Z.2
  n := 1
  axis := .inl (nonparallel k.xz
    k.qx k.qz)
  diff := by
    by_contra! h
    exact k.ne (send_inj k.dx k.cx (Prod.ext h.1 h.2))
  centerC := fun h => k.cz ((axis_change k.cx Z).mp h)
  centerD := fun h => k.dz ((axis_change k.dx Z).mp h)

theorem proj_second : k.proj.poleR = some Q.1 := by
  have h := k.xz
  apply Eq.symm
  apply (pole_some (.inr (nonparallel h k.qx k.qz)) _).mpr
  dsimp [proj]
  linear_combination -(meet_read k.qx k.qz)

theorem proj_first : k.proj.poleQ = some P.1 := by
  have h : X ≠ Y := by intro e; exact k.cx (e.symm ▸ k.cy)
  have hne := nonparallel h k.px k.py
  have h₁ := (axis_change k.dx Y).mpr k.dy
  have h₂ := (axis_change k.cx Y).mpr k.cy
  have hh : k.proj.dx ≠ 0 ∨ k.proj.dy ≠ 0 :=
    k.proj.diff.imp (fun h => sub_ne_zero.mpr h) (fun h => sub_ne_zero.mpr h)
  apply Eq.symm
  apply (pole_some hh _).mpr
  apply mul_left_cancel₀ hne
  simp only [Projection.dx,Projection.dy,proj]
  linear_combination h₁ - h₂ - ((send X k.D).2-(send X k.C).2)*(meet_read k.px k.py)

end Pair

#print axioms height_ne
#print axioms height_zero
#print axioms send_inj
#print axioms axis_change
#print axioms collinear_change
#print axioms nonparallel
#print axioms meet_read
#print axioms Pair.proj
#print axioms Pair.proj_second
#print axioms Pair.proj_first
end
end OrchardAudit86.GP.Local
