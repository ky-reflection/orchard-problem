import Orchard.CubicLine
import research.phase86.PoleStepMatrix

/-! Minimal triangular faces and uniqueness of the matching at a shared
base. The vertices are affine forms on the actual Orchard.Point chart.
Only incidences and signs of the two non-boundary labels are needed. -/
open Orchard Orchard.RealRows
namespace OrchardAudit86.APGeoRoom
noncomputable section

abbrev Dual := ℝ × ℝ × ℝ
def eval (x : Dual) (p : Point) : ℝ := x.1*p.1+x.2.1*p.2+x.2.2

theorem interpolation (x : Dual) (p q : Point) (t : ℝ) :
    eval x (along p q t) = (1-t)*eval x p + t*eval x q := by
  simp only [eval,along]
  ring

/-- Vertices x,y are the two oriented base endpoints, w is an apex.
q and v support the two other sides. r and u are the third labels at
x and y respectively. The strict products express the empty interior. -/
def Face (x y : Dual) (q r u v : Point) : Prop :=
  ∃ w : Dual, eval w q = 0 ∧ eval w v = 0 ∧
    0 < eval y r * eval w r ∧ 0 < eval x u * eval w u

def Rooms (x y : Dual) (q r u v : Point) : Prop :=
  Face x y q r u v ∧ Face x y r q v u

theorem Rooms.turn {x y : Dual} {q r u v : Point} (h : Rooms x y q r u v) :
    Rooms y x u v q r := by
  obtain ⟨⟨w,e,f,g,k⟩,⟨w',e',f',g',k'⟩⟩ := h
  exact ⟨⟨w',f',e',k',g'⟩,⟨w,f,e,k,g⟩⟩

theorem Rooms.flip {x y : Dual} {q r u v : Point} (h : Rooms x y q r u v) :
    Rooms x y r q v u := ⟨h.2,h.1⟩

theorem same_apex_side {p q r : Point} {y w w' : Dual} (hne : p ≠ q)
    (hr : r ∈ line p q) (hw : eval w q = 0) (hw' : eval w' q = 0)
    (h : 0 < eval y r * eval w r) (h' : 0 < eval y r * eval w' r) :
    0 < eval w p * eval w' p := by
  obtain ⟨t,rfl⟩ := exists_param hne hr
  have hu := mul_pos h h'
  rw [interpolation w, interpolation w',hw,hw'] at hu
  have hh : 0 < (eval y (along p q t) * (1-t))^2 * (eval w p * eval w' p) := by
    convert hu using 1
    ring
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem face_lock {p q r u v : Point} {x y : Dual}
    (hxp : eval x p = 0) (hq : p ≠ q) (hu : p ≠ u)
    (hr : r ∈ line p q) (hv : v ∈ line p u) (h : Face x y q r u v) :
    ¬Face x y q r v u := by
  obtain ⟨w,ew,ev,ar,au⟩ := h
  rintro ⟨w',ew',eu,br,bv⟩
  have hp := same_apex_side hq hr ew ew' ar br
  obtain ⟨t,rfl⟩ := exists_param hu hv
  rw [interpolation] at ev
  rw [interpolation x,interpolation w',hxp,eu] at bv
  have pos := mul_pos au bv
  have id :
      eval x u * eval w u *
        (((1-t)*0+t*eval x u)*((1-t)*eval w' p+t*0))
      = -(eval x u*(1-t))^2 * (eval w p*eval w' p) := by
    linear_combination (eval x u)^2*(1-t)*eval w' p*ev
  rw [id] at pos
  exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hp.le)

#print axioms interpolation
#print axioms Rooms.turn
#print axioms Rooms.flip
#print axioms same_apex_side
#print axioms face_lock
end
end OrchardAudit86.APGeoRoom
