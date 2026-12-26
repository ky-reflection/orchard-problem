import research.translation.GTransform
import research.translation.CanonicalSemantics

/- Projective charts for the input as well as the output. A pullback is
proved full by testing the line at infinity, and line-free by testing
the homogeneous restriction at four affine arguments. -/
namespace OrchardAudit86.Chart
open Orchard Orchard.Homogeneous Orchard.ProjectiveCubic Orchard.RealRows.TheoremC
open OrchardPlane (Form)
noncomputable section
open scoped Classical

theorem cancel (p : Homogeneous) (u v : ℝ) : (p.shear u v).shear (-u) (-v) = p := by
  apply Homogeneous.ext <;> simp [shear,den]; ring

theorem undo (p : Homogeneous) (u v : ℝ) : (p.shear (-u) (-v)).shear u v = p := by
  simpa using cancel p (-u) (-v)

theorem linear (p q : Homogeneous) (a b u v : ℝ) :
    (comb p q a b).shear u v = comb (p.shear u v) (q.shear u v) a b := by
  apply Homogeneous.ext <;> simp [shear,den,comb]; ring

def matrix (u v : ℝ) : Rechart :=
  ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨-u,-v,1⟩,by simp [det]⟩

theorem back (u v : ℝ) (p : Homogeneous) :
    (matrix u v).back p = p.shear u v := by
  apply Homogeneous.ext <;>
    simp [matrix,Rechart.back,Rechart.u,Rechart.v,Rechart.w,dot,shear,den]; ring

def Free (F : Form ℝ) : Prop :=
  ∀ p q, Independent p q → ∃ a b, value F (comb p q a b) ≠ 0

variable {F : Form ℝ} {u v : ℝ}

theorem Free.full (hf : Free F) : F.full := by
  obtain ⟨a,b,e⟩ := hf ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨⟨0,0,1⟩,by simp [det]⟩
  by_contra fail
  unfold Form.full at fail
  push Not at fail
  obtain ⟨i,j,k,l⟩ := fail
  simp [comb,value,i,j,k,l] at e

theorem Free.noLine (hf : Free F) : F.noLine := by
  intro x y a b h
  let p := lift (x,y)
  let q : Homogeneous := ⟨a,b,0⟩
  have ind : Independent p q := by
    rcases h with e|e
    · exact ⟨⟨0,1,0⟩,by simpa [p,q,det,lift] using e⟩
    exact ⟨⟨1,0,0⟩,by simpa [p,q,det,lift] using e⟩
  obtain ⟨i,j,e⟩ := hf p q ind
  by_contra! bad
  have f (s : ℝ) : value F p + s*D F p q + s^2*D F q p + s^3*value F q = 0 := by
    have eq : comb p q 1 s = lift (x+a*s,y+b*s) := by
      apply Homogeneous.ext <;> simp [comb,p,q,lift] <;> ring
    have t := value_comb F p q 1 s
    rw [eq,value_lift,bad] at t
    simpa using t.symm
  have r : value F p = 0 := by simpa using f 0
  have z : D F p q = 0 := by linarith only [f 1,f 2,f (-1),r]
  have t : D F q p = 0 := by linarith only [f 1,f (-1),r]
  have w : value F q = 0 := by linarith only [f 1,r,z,t]
  simp [value_comb,r,z,t,w] at e

def Pull (u v : ℝ) (C G : Curve) := ∀ p : Homogeneous,
  value G.F p = value C.F (p.shear u v)

theorem pull_exists (C : Curve) (u v : ℝ) : ∃ G, Pull u v C G := by
  obtain ⟨F,h⟩ := (matrix u v).pullback C.F
  simp only [back] at h
  have hf : Free F := by
    rintro p q ⟨r,hr⟩
    have ind : Independent (p.shear u v) (q.shear u v) :=
      ⟨r.shear u v,by rwa [det_shear]⟩
    obtain ⟨a,b,k⟩ := no_projective_line C.full C.noLine ind
    exact ⟨a,b,by rwa [h,linear]⟩
  exact ⟨⟨F,hf.full,hf.noLine⟩,h⟩

variable {C G : Curve}

theorem Pull.reverse (h : Pull u v C G) : Pull (-u) (-v) G C := by
  intro p
  rw [h,undo]

theorem Pull.polar (h : Pull u v C G) (p q : Homogeneous) :
    D G.F p q = D C.F (p.shear u v) (q.shear u v) := by
  have eq (a : ℝ) := h (comb p q 1 a)
  have f := eq 1
  have g := eq (-1)
  rw [linear,value_comb,value_comb,h p,h q] at f g
  linarith only [f,g]

#print axioms pull_exists
#print axioms Pull.reverse
#print axioms Pull.polar
end
end OrchardAudit86.Chart
