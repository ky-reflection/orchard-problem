import Orchard.CubicRegular
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Limits of chords through a fixed point

Convergence is expressed using nonzero representatives in three real
coordinates. A family may cross the line at infinity. In particular the
canonical normalization used for equality is never assumed continuous.
-/

noncomputable section
open scoped Classical
open Filter Topology

namespace Orchard.ProjectiveCubic
open Homogeneous (det)
open OrchardPlane (Form)

variable {ι : Type*} {l : Filter ι} {X Y Z : ι → Homogeneous}
  {P Q R : Homogeneous} {a b : ι → ℝ} {u v : ℝ}

structure Approaches (X : ι → Homogeneous) (l : Filter ι) (P : Homogeneous) : Prop where
  x : Tendsto (fun i => (X i).x) l (𝓝 P.x)
  y : Tendsto (fun i => (X i).y) l (𝓝 P.y)
  z : Tendsto (fun i => (X i).z) l (𝓝 P.z)

theorem approaches_const (P : Homogeneous) : Approaches (fun _ => P) l P :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩

theorem Approaches.combination (h : Approaches X l P) (h' : Approaches Y l Q)
    (hu : Tendsto a l (𝓝 u)) (hv : Tendsto b l (𝓝 v)) :
    Approaches (fun i => comb (X i) (Y i) (a i) (b i)) l (comb P Q u v) :=
  ⟨(hu.mul h.x).add (hv.mul h'.x), (hu.mul h.y).add (hv.mul h'.y),
   (hu.mul h.z).add (hv.mul h'.z)⟩

theorem Approaches.scaled (h : Approaches X l P) (u : ℝ) :
    Approaches (fun i => (X i).scale u) l (P.scale u) :=
  ⟨tendsto_const_nhds.mul h.x,tendsto_const_nhds.mul h.y,tendsto_const_nhds.mul h.z⟩

theorem Approaches.determinant (h : Approaches X l P) (h' : Approaches Y l Q)
    (h'' : Approaches Z l R) :
    Tendsto (fun i => det (X i) (Y i) (Z i)) l (𝓝 (det P Q R)) :=
  ((((((h.x.mul h'.y).mul h''.z).add ((h'.x.mul h''.y).mul h.z)).add
    ((h''.x.mul h.y).mul h'.z)).sub ((h'.x.mul h.y).mul h''.z)).sub
    ((h''.x.mul h'.y).mul h.z)).sub ((h.x.mul h''.y).mul h'.z)

theorem Approaches.cubic (h : Approaches X l P) (F : Form ℝ) :
    Tendsto (fun i => value F (X i)) l (𝓝 (value F P)) := by
  have c (a : ℝ) : Tendsto (fun _ => a) l (𝓝 a) := tendsto_const_nhds
  have h₁ := ((((c F.c30).mul h.x).add ((c F.c20).mul h.z)).mul h.x).add
    ((c F.c10).mul (h.z.pow 2))
  have h₂ := ((((c F.c21).mul h.x).add ((c F.c11).mul h.z)).mul h.x).add
    ((c F.c01).mul (h.z.pow 2))
  have h₃ := ((c F.c12).mul h.x).add ((c F.c02).mul h.z)
  exact ((((h₁.mul h.x).add ((c F.c00).mul (h.z.pow 3))).add
    (h₂.mul h.y)).add (h₃.mul (h.y.pow 2))).add ((c F.c03).mul (h.y.pow 3))

theorem Approaches.grad (h : Approaches X l P) (F : Form ℝ) :
    Approaches (fun i => gradient F (X i)) l (gradient F P) := by
  have c (a : ℝ) : Tendsto (fun _ => a) l (𝓝 a) := tendsto_const_nhds
  constructor
  · have hx := ((((c (3*F.c30)).mul h.x).add ((c (2*F.c20)).mul h.z)).mul h.x).add
      ((c F.c10).mul (h.z.pow 2))
    have hy := (((c (2*F.c21)).mul h.x).add ((c F.c11).mul h.z)).mul h.y
    exact (hx.add hy).add ((c F.c12).mul (h.y.pow 2))
  · have hx := ((((c F.c21).mul h.x).add ((c F.c11).mul h.z)).mul h.x).add
      ((c F.c01).mul (h.z.pow 2))
    have hy := ((c 2).mul (((c F.c12).mul h.x).add ((c F.c02).mul h.z))).mul h.y
    exact (hx.add hy).add ((c (3*F.c03)).mul (h.y.pow 2))
  · have hx := (((c F.c20).mul (h.x.pow 2)).add (((c F.c11).mul h.x).mul h.y)).add
      ((c F.c02).mul (h.y.pow 2))
    have hz := ((c 2).mul (((c F.c10).mul h.x).add ((c F.c01).mul h.y))).mul h.z
    exact (hx.add hz).add ((c (3*F.c00)).mul (h.z.pow 2))

theorem Approaches.polar (h : Approaches X l P) (h' : Approaches Y l Q) (F : Form ℝ) :
    Tendsto (fun i => D F (X i) (Y i)) l (𝓝 (D F P Q)) := by
  have g := h.grad F
  exact ((g.x.mul h'.x).add (g.y.mul h'.y)).add (g.z.mul h'.z)

theorem Approaches.secant_limit (h : Approaches X l P) (h' : Approaches Y l Q) (F : Form ℝ) :
    Approaches (fun i => secant F (X i) (Y i)) l (secant F P Q) :=
  h.combination h' (h'.polar h F) (h.polar h' F).neg

variable {C : Curve} {p q : Pt C} {x y : ι → Pt C}

theorem Frame.limits (f : Frame p) (h : Approaches X l P) :
    Tendsto (fun i => f.a (X i)) l (𝓝 (f.a P)) ∧
    Tendsto (fun i => f.L (X i)) l (𝓝 (f.L P)) ∧
    Approaches (fun i => f.regular (X i)) l (f.regular P) := by
  have hp := approaches_const (l := l) p.rep
  have hu := approaches_const (l := l) f.tangent
  have ht := approaches_const (l := l) f.transverse
  have ha := (h.determinant hu ht).div_const f.delta
  have hb := (hp.determinant h ht).div_const f.delta
  have hc := (hp.determinant hu h).div_const f.delta
  have hv := hp.combination hu ha hb
  have hm := (ha.mul (hu.polar hp C.F)).add (hb.mul (hu.cubic C.F))
  have hl := ((hv.polar ht C.F).add (hc.mul (ht.polar hv C.F))).add
    ((hc.pow 2).mul (ht.cubic C.F))
  have hw := hu.combination ht hl (hb.neg.mul hm)
  exact ⟨ha,hl,hp.combination hw (hw.cubic C.F)
    ((ha.mul hl).neg.mul (hm.mul (hp.polar ht C.F)))⟩

/-- A limit of projective points can be witnessed by any representatives
    converging to the fixed normalized representative. -/
def PointLimit (x : ι → Pt C) (l : Filter ι) (p : Pt C) : Prop :=
  ∃ X : ι → Homogeneous, Approaches X l p.rep ∧ ∀ᶠ i in l, Represents (x i) (X i)

theorem PointLimit.of_rep (h : Approaches X l P) (hp : Represents p P)
    (he : ∀ᶠ i in l, Represents (x i) (X i)) : PointLimit x l p := by
  obtain ⟨a,ha,rfl⟩ := hp
  have h' := h.scaled a⁻¹
  have heq : (p.rep.scale a).scale a⁻¹ = p.rep := by
    rw [Homogeneous.scale_scale,inv_mul_cancel₀ ha]
    exact Homogeneous.ext (one_mul _) (one_mul _) (one_mul _)
  rw [heq] at h'
  exact ⟨_,h',he.mono fun _ hi => hi.scale (inv_ne_zero ha)⟩

theorem PointLimit.separate (h : PointLimit x l p) (h' : PointLimit y l q) (hne : p ≠ q) :
    ∀ᶠ i in l, x i ≠ y i := by
  obtain ⟨X,hx,he⟩ := h
  obtain ⟨Y,hy,he'⟩ := h'
  obtain ⟨T,hT⟩ := Pt.independent hne
  have ht := (hx.determinant hy (approaches_const T)).eventually_ne hT
  filter_upwards [he,he',ht] with i hi hi' hd
  obtain ⟨a,_,ha⟩ := hi
  obtain ⟨b,_,hb⟩ := hi'
  intro heq
  apply hd
  rw [ha,hb,heq,det_scale_left,det_flip,det_scale_left,det_repeat]
  ring1

theorem PointLimit.unique [l.NeBot] (h : PointLimit x l p) (h' : PointLimit y l q)
    (he : x =ᶠ[l] y) : p = q := by
  by_contra hn
  obtain ⟨i,hne,heq⟩ := ((h.separate h' hn).and he).exists
  exact hne heq

theorem PointLimit.star_left (h : PointLimit x l p) (q : Pt C)
    (hne : ∀ᶠ i in l, q ≠ x i) :
    PointLimit (fun i => star q (x i)) l (star q p) := by
  obtain ⟨X,hx,he⟩ := h
  by_cases hqp : q = p
  · subst q
    obtain ⟨f⟩ := frame_nonempty p
    obtain ⟨ha,hl,hr⟩ := f.limits hx
    apply PointLimit.of_rep hr f.regular_center
    filter_upwards [he,hne,ha.eventually_ne (by rw [f.a_self]; exact one_ne_zero),
      hl.eventually_ne (by rw [f.L_self]; exact f.transverse_ne)] with i hi hn h₁ h₂
    exact f.regular_spec hi hn h₁ h₂
  · apply PointLimit.of_rep ((approaches_const q.rep).secant_limit hx C.F)
      (represents_secant hqp (represents_self p))
    filter_upwards [he,hne] with i hi hn
    exact represents_secant hn hi

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Frame.limits
#print axioms Orchard.ProjectiveCubic.PointLimit.unique
#print axioms Orchard.ProjectiveCubic.PointLimit.star_left
