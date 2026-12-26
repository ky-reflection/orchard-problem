import research.phase86.APGeoGaugeLinear
import Orchard.CubicLine
open Finset Orchard Orchard.RealRows
namespace OrchardAudit86.Cal
open Anchor APGeo
open scoped Classical
noncomputable section

variable {S : Finset Point}

structure Data (S : Finset Point) where
  a : Row
  b : Row
  c : Row
  hd : det a b c ≠ 0
  P : Set Point
  Q : Set Point
  R : Set Point
  hp : IsLine P
  hq : IsLine Q
  hr : IsLine R
  p : ∀ u : Point, u ∈ P ↔ ev b u = 0
  q : ∀ u : Point, u ∈ Q ↔ ev a u = 0
  r : ∀ u : Point, u ∈ R ↔ ev a u = ev b u

theorem normalized_x {a b c x : ℝ} (_hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    norm a b c = vert x ↔ a ≠ 0 ∧ b = 0 ∧ c = -x*a := by
  by_cases ha : a = 0
  · by_cases hb : b = 0 <;> simp [norm,ha,hb,vert]
  simp [norm,ha,vert,div_eq_iff ha]

theorem normalized_y {a b c x : ℝ} (_hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    norm a b c = horiz x ↔ a = 0 ∧ b ≠ 0 ∧ c = -x*b := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [norm,ha,hb,horiz]
    simp [norm,ha,hb,horiz,div_eq_iff hb]
  simp [norm,ha,horiz]

theorem normalized_z {a b c x : ℝ} (_hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    norm a b c = APGeo.diag x ↔ a ≠ 0 ∧ a = b ∧ c = -x*a := by
  by_cases ha : a = 0
  · by_cases hb : b = 0 <;> simp [norm,ha,hb,APGeo.diag]
  simp [norm,ha,APGeo.diag,div_eq_iff ha,eq_comm]

theorem interpolate (p q : Point) (t : ℝ) (a : Row) :
    ev a (along p q t) = (1-t)*ev a p + t*ev a q := by
  unfold ev along
  ring

namespace Data
variable (D : Data S)

def frame : Frame S where
  U := cross D.b D.c
  V := cross D.c D.a
  O := cross D.a D.b
  lab p := norm (ev D.a p) (ev D.b p) (ev D.c p)
  normal _ _ := normal _ _ _
  actual p _ := actual D.hd p

theorem xform (p : Point) (x : ℝ) :
    D.frame.lab p = vert x ↔
    ev D.a p ≠ 0 ∧ ev D.b p = 0 ∧ ev D.c p = -x*ev D.a p :=
  normalized_x (nonzero D.hd p)

theorem yform (p : Point) (x : ℝ) :
    D.frame.lab p = horiz x ↔
    ev D.a p = 0 ∧ ev D.b p ≠ 0 ∧ ev D.c p = -x*ev D.b p :=
  normalized_y (nonzero D.hd p)

theorem zform (p : Point) (x : ℝ) :
    D.frame.lab p = APGeo.diag x ↔
    ev D.a p ≠ 0 ∧ ev D.a p = ev D.b p ∧ ev D.c p = -x*ev D.a p :=
  normalized_z (nonzero D.hd p)

theorem collinear {p q r : Point} {x y : ℝ}
    (hr : Regular S p q r) (hx : D.frame.lab p = vert x) (hy : D.frame.lab q = horiz y) :
    hits (D.frame.lab r) x y := by
  obtain ⟨_,hb,hc⟩ := (D.xform p x).mp hx
  obtain ⟨ha,_,hcy⟩ := (D.yform q y).mp hy
  have e : ev D.a r*x+ev D.b r*y+ev D.c r = 0 := by
    obtain ⟨t,he⟩ := exists_param hr.pq hr.col
    rw [he,interpolate,interpolate,interpolate,ha,hb,hc,hcy]
    ring
  obtain ⟨k,hk,u,v,w⟩ := proportional (nonzero D.hd r)
  apply mul_left_cancel₀ hk
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← show ev D.a r = k*(D.frame.lab r).a from u,
    ← show ev D.b r = k*(D.frame.lab r).b from v,← show ev D.c r = k*(D.frame.lab r).c from w,mul_zero]
  exact e

theorem reads (s : Bool) : Reads D.frame s := by
  intro p _ i hi
  have rep : Represents (comb D.a D.b D.c (slot s i)) p := by
    cases s <;> simp [Frame.track,frame,Anchor.Track.At,comb,combine,Represents,
      slot,vert,horiz,mul_comm,add_comm] at hi ⊢ <;> exact hi
  obtain ⟨ha,hb,hc⟩ := recover rep
  have hn := rep.1
  cases s
  · apply (D.yform _ _).mpr
    simp only [slot,horiz,Bool.false_eq_true,ite_false,zero_mul,one_mul] at ha hb hc
    refine ⟨(mul_eq_zero.mp ha).resolve_right hn,?_,?_⟩
    · exact left_ne_zero_of_mul (hb.symm ▸ D.hd)
    · apply mul_right_cancel₀ hn
      simp only [slot,horiz,Bool.false_eq_true,ite_false]
      rw [mul_assoc,hb,hc]
  · apply (D.xform _ _).mpr
    simp only [slot,vert,ite_true,zero_mul,one_mul] at ha hb hc
    refine ⟨?_,(mul_eq_zero.mp hb).resolve_right hn,?_⟩
    · exact left_ne_zero_of_mul (ha.symm ▸ D.hd)
    · apply mul_right_cancel₀ hn
      simp only [slot,vert,ite_true]
      rw [mul_assoc,ha,hc]

def gauge : Gauge S where
  F := D.frame
  P := D.P
  Q := D.Q
  R := D.R
  hp := D.hp
  hq := D.hq
  hr := D.hr
  onP p _ x hx := (D.p p).mpr ((D.xform _ _).mp hx).2.1
  onQ p _ y hy := (D.q p).mpr ((D.yform _ _).mp hy).1
  onR p _ z hz := (D.r p).mpr ((D.zform _ _).mp hz).2.1
  offP p _ hp hq := by
    have hn : ev D.a p ≠ 0 := mt (D.q p).mpr hq
    exact ⟨-(ev D.c p / ev D.a p),(D.xform _ _).mpr
      ⟨hn,(D.p p).mp hp,by rw [neg_neg,div_mul_cancel₀ _ hn]⟩⟩
  offQ p _ hq hp := by
    have hn : ev D.b p ≠ 0 := mt (D.p p).mpr hp
    exact ⟨-(ev D.c p / ev D.b p),(D.yform _ _).mpr
      ⟨(D.q p).mp hq,hn,by rw [neg_neg,div_mul_cancel₀ _ hn]⟩⟩
  offR p _ hr hp := by
    have he := (D.r p).mp hr
    have hn : ev D.a p ≠ 0 := fun h => hp ((D.p p).mpr (he.symm.trans h))
    exact ⟨-(ev D.c p / ev D.a p),(D.zform _ _).mpr
      ⟨hn,he,by rw [neg_neg,div_mul_cancel₀ _ hn]⟩⟩
  col := D.collinear
  reads := D.reads

end Data

#print axioms normalized_x
#print axioms normalized_y
#print axioms normalized_z
#print axioms interpolate
#print axioms Data.frame
#print axioms Data.xform
#print axioms Data.yform
#print axioms Data.zform
#print axioms Data.collinear
#print axioms Data.reads
#print axioms Data.gauge
end
end OrchardAudit86.Cal
