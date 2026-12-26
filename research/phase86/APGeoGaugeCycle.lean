import research.phase86.APGeoGaugeData
open Finset Orchard
namespace OrchardAudit86.Cal.Data
open Anchor APGeo
open scoped Classical
noncomputable section
variable {S : Finset Point}

theorem evsub (a b : Row) (p : Point) : ev (b-a) p = ev b p - ev a p := by
  simp only [ev,Prod.fst_sub,Prod.snd_sub]
  ring

theorem evneg (a : Row) (p : Point) : ev (-a) p = -ev a p := by
  simp [ev]
  ring

variable (D : Data S)

def rot : Data S where
  a := D.b-D.a
  b := -D.a
  c := D.c
  hd := by
    have he : det (D.b-D.a) (-D.a) D.c = det D.a D.b D.c := by
      simp [det,dot,cross]
      ring
    rw [he]
    exact D.hd
  P := D.Q
  Q := D.R
  R := D.P
  hp := D.hq
  hq := D.hr
  hr := D.hp
  p u := by rw [D.q,evneg,neg_eq_zero]
  q u := by rw [D.r,evsub,sub_eq_zero,eq_comm]
  r u := by rw [D.p,evsub,evneg]; constructor <;> intro h <;> linarith

theorem next : Transition D.gauge D.rot.gauge where
  p := rfl
  q := rfl
  r := rfl
  x u _ t h := by
    obtain ⟨ha,hb,hc⟩ := (D.xform u t).mp h
    apply (D.rot.zform u (-t)).mpr
    dsimp only [rot]
    rw [evsub,evneg,hb,zero_sub]
    exact ⟨neg_ne_zero.mpr ha,rfl,by rw [hc]; ring⟩
  y u _ t h := by
    obtain ⟨ha,hb,hc⟩ := (D.yform u t).mp h
    apply (D.rot.xform u t).mpr
    dsimp only [rot]
    rw [evsub,evneg,ha,sub_zero,neg_zero]
    exact ⟨hb,rfl,hc⟩
  z u _ t h := by
    obtain ⟨ha,hb,hc⟩ := (D.zform u t).mp h
    apply (D.rot.yform u (-t)).mpr
    dsimp only [rot]
    rw [evsub,evneg,← hb,sub_self]
    exact ⟨rfl,neg_ne_zero.mpr ha,by rw [hc]; ring⟩

theorem cube : D.rot.rot.rot = D := by
  have he : -D.a - (D.b-D.a) = -D.b := by abel
  cases D
  simp only [rot] at *
  simp [he]

def atlas : Atlas S where
  C := fun r => match r with
    | .xy => D.gauge
    | .yz => D.rot.gauge
    | .zx => D.rot.rot.gauge
  next := by
    intro r
    cases r
    · exact D.next
    · exact D.rot.next
    · have h := D.rot.rot.next
      rw [D.cube] at h
      exact h

#print axioms evsub
#print axioms evneg
#print axioms rot
#print axioms next
#print axioms cube
#print axioms atlas
end
end OrchardAudit86.Cal.Data
