import research.translation.GOrder
import research.translation.CLattice

/-! Pull a homogeneous cubic through a nonsingular chart. Classification
is done afterwards, so a component can move to infinity. -/
noncomputable section
set_option maxHeartbeats 1200000
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic (value value_lift value_scale dot)
open Homogeneous (lift)
open OrchardPlane (Form)

namespace Rechart
variable (g : Rechart)

def u : Homogeneous :=
  ⟨g.b.y*g.c.z-g.b.z*g.c.y,g.a.z*g.c.y-g.a.y*g.c.z,g.a.y*g.b.z-g.a.z*g.b.y⟩
def v : Homogeneous :=
  ⟨g.b.z*g.c.x-g.b.x*g.c.z,g.a.x*g.c.z-g.a.z*g.c.x,g.a.z*g.b.x-g.a.x*g.b.z⟩
def w : Homogeneous :=
  ⟨g.b.x*g.c.y-g.b.y*g.c.x,g.a.y*g.c.x-g.a.x*g.c.y,g.a.x*g.b.y-g.a.y*g.b.x⟩

def map (P : Homogeneous) : Homogeneous := ⟨dot g.a P,dot g.b P,dot g.c P⟩
def back (P : Homogeneous) : Homogeneous := ⟨dot g.u P,dot g.v P,dot g.w P⟩

theorem back_map (P) : g.back (g.map P) = P.scale g.D := by
  apply Homogeneous.ext <;> simp only [back,map,u,v,w,dot,Homogeneous.scale,D,Homogeneous.det] <;> ring

theorem back_scale (P) (a : ℝ) : g.back (P.scale a) = (g.back P).scale a := by
  apply Homogeneous.ext <;> simp only [back,dot,Homogeneous.scale] <;> ring

theorem map_lift (p) : g.map (lift p) = ⟨form g.a p,form g.b p,form g.c p⟩ := by
  simp [map,dot,lift,form]

theorem image_inj {p q} (hp : g.good p) (hq : g.good q) (eq : g.image p = g.image q) : p = q := by
  have aux (p) (h : g.good p) :
      (g.back (lift (g.image p))).scale (form g.c p) = (lift p).scale g.D := by
    rw [← back_scale,normalized _ h,← map_lift,back_map]
  have a := aux p hp
  have b := aux q hq
  rw [eq] at a
  have e1 := congrArg Homogeneous.z a
  have e2 := congrArg Homogeneous.z b
  simp only [Homogeneous.scale,lift,mul_one] at e1 e2
  have nz := right_ne_zero_of_mul (e2.trans_ne g.nz)
  have he := mul_right_cancel₀ nz (e1.trans e2.symm)
  rw [he,b] at a
  exact Prod.ext (mul_left_cancel₀ g.nz (congrArg Homogeneous.x a.symm))
    (mul_left_cancel₀ g.nz (congrArg Homogeneous.y a.symm))

private def CubicFun (f : Homogeneous → ℝ) := ∃ F : Form ℝ, ∀ p, value F p = f p

private theorem add {f h : Homogeneous → ℝ} (a : CubicFun f) (b : CubicFun h) :
    CubicFun (fun p => f p + h p) := by
  obtain ⟨F,hF⟩ := a
  obtain ⟨G,hG⟩ := b
  refine ⟨⟨F.c30+G.c30,F.c21+G.c21,F.c12+G.c12,F.c03+G.c03,F.c20+G.c20,
    F.c11+G.c11,F.c02+G.c02,F.c10+G.c10,F.c01+G.c01,F.c00+G.c00⟩,?_⟩
  intro p
  change _ = f p + h p
  rw [← hF,← hG]
  simp only [value]
  ring

private theorem monomial (t : ℝ) (A B C : Homogeneous) :
    CubicFun (fun p => t * dot A p * dot B p * dot C p) := by
  refine ⟨⟨t*(A.x*B.x*C.x),
    t*(A.x*B.x*C.y+A.x*B.y*C.x+A.y*B.x*C.x),
    t*(A.y*B.y*C.x+A.y*B.x*C.y+A.x*B.y*C.y),
    t*(A.y*B.y*C.y),
    t*(A.x*B.x*C.z+A.x*B.z*C.x+A.z*B.x*C.x),
    t*(A.x*B.y*C.z+A.x*B.z*C.y+A.y*B.x*C.z+A.y*B.z*C.x+A.z*B.x*C.y+A.z*B.y*C.x),
    t*(A.y*B.y*C.z+A.y*B.z*C.y+A.z*B.y*C.y),
    t*(A.z*B.z*C.x+A.z*B.x*C.z+A.x*B.z*C.z),
    t*(A.z*B.z*C.y+A.z*B.y*C.z+A.y*B.z*C.z),
    t*(A.z*B.z*C.z)⟩,?_⟩
  intro p
  simp only [value,dot]
  ring

theorem pullback (F : Form ℝ) :
    ∃ G : Form ℝ, ∀ P, value G P = value F (g.back P) := by
  have a := add (monomial F.c30 g.u g.u g.u) (monomial F.c21 g.u g.u g.v)
  have b := add (monomial F.c12 g.u g.v g.v) (monomial F.c03 g.v g.v g.v)
  have c := add (monomial F.c20 g.u g.u g.w) (monomial F.c11 g.u g.v g.w)
  have d := add (monomial F.c02 g.v g.v g.w) (monomial F.c10 g.u g.w g.w)
  have e := add (monomial F.c01 g.v g.w g.w) (monomial F.c00 g.w g.w g.w)
  obtain ⟨G,hG⟩ := add (add a b) (add c (add d e))
  refine ⟨G,fun P => ?_⟩
  rw [hG]
  simp only [value,back]
  ring

/-- The nontrivial equation remains nontrivial even if it is no longer full. -/
theorem support {F : Form ℝ} (hf : F.full) :
    ∃ G : Form ℝ, (∃ P, value G P ≠ 0) ∧
      ∀ p : Point, g.good p → F.value p.1 p.2 = 0 → G.value (g.image p).1 (g.image p).2 = 0 := by
  obtain ⟨G,hG⟩ := g.pullback F
  refine ⟨G,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := full_nonzero hf
    refine ⟨g.map (lift (x,y)),?_⟩
    rw [hG,back_map,value_scale,value_lift]
    exact mul_ne_zero (pow_ne_zero 3 g.nz) hxy
  intro p hp he
  have h := hG (g.map (lift p))
  rw [back_map,value_scale,value_lift,he,mul_zero,map_lift,← g.normalized hp,value_scale,value_lift] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hp)
end Rechart

namespace FrameGrid
def Component (A : Finset Point) :=
  (∃ l : Set Point, IsLine l ∧ ∀ p ∈ A, p ∈ l) ∨ (∃ f, Shape f ∧ ∀ p ∈ A, f p.1 p.2 = 0)

private theorem residual (F : Form ℝ) (hn : ∃ P, value F P ≠ 0) (h : ¬ F.full) :
    ∃ Q : Quad, Q.Nonzero ∧ ∀ p : Point, F.value p.1 p.2 = 0 → Q.On p := by
  unfold Form.full at h
  push Not at h
  obtain ⟨a,b,c,d⟩ := h
  let Q : Quad := ⟨F.c20,F.c11,F.c02,F.c10,F.c01,F.c00⟩
  refine ⟨Q,?_,?_⟩
  · by_contra he
    unfold Quad.Nonzero at he
    push Not at he
    obtain ⟨P,hP⟩ := hn
    apply hP
    by_cases hz : P.z = 0
    · simp [value,hz,a,b,c,d]
    have e : value F P = P.z^3 * Q.value (P.x/P.z) (P.y/P.z) := by
      simp only [value,Quad.value,Q,a,b,c,d]
      field_simp
      ring
    rw [e,he,mul_zero]
  · intro p e
    unfold Quad.On
    simp only [Form.value,Quad.value,Q,a,b,c,d] at e ⊢
    linarith

theorem pieces (A : Finset Point) (F : Form ℝ) (hn : ∃ P, value F P ≠ 0)
    (ha : ∀ p ∈ A, F.value p.1 p.2 = 0) :
    ∃ U V W : Finset Point, U ⊆ A ∧ V ⊆ A ∧ W ⊆ A ∧ A ⊆ U ∪ V ∪ W ∧
      Component U ∧ Component V ∧ Component W := by
  have empty : Component ∅ := .inl ⟨linearLine 1 0 0,
    isLine_iff_linear.mpr ⟨1,0,0,.inl one_ne_zero,rfl⟩,by simp⟩
  have rest (U : Finset Point) (Q : Quad) (hq : Q.Nonzero)
      (e : ∀ p ∈ A, p ∈ U ∨ Q.On p) :
      ∃ V W : Finset Point, V ⊆ A ∧ W ⊆ A ∧ A ⊆ U ∪ V ∪ W ∧ Component V ∧ Component W := by
    by_cases hl : Q.LineFree
    · refine ⟨A.filter Q.On,∅,filter_subset _ _,empty_subset _,?_,
        .inr ⟨_,.inr ⟨Q,hl,rfl⟩,fun _ h => (mem_filter.mp h).2⟩,empty⟩
      intro p hp
      exact mem_union_left _ (mem_union.mpr ((e p hp).imp_right fun h => mem_filter.mpr ⟨hp,h⟩))
    obtain ⟨l,m,hl,hm,h⟩ := Quad.split hq hl
    refine ⟨A.filter (· ∈ l),A.filter (· ∈ m),filter_subset _ _,filter_subset _ _,?_,
      .inl ⟨_,hl,fun _ h => (mem_filter.mp h).2⟩,.inl ⟨_,hm,fun _ h => (mem_filter.mp h).2⟩⟩
    intro p hp
    simp only [mem_union,mem_filter]
    rcases e p hp with hx|hx
    · exact .inl (.inl hx)
    rcases h p hx with hy|hy
    · exact .inl (.inr ⟨hp,hy⟩)
    exact .inr ⟨hp,hy⟩
  by_cases hf : F.full
  · by_cases hl : F.noLine
    · exact ⟨A,∅,∅,Subset.refl _,empty_subset _,empty_subset _,by simp,
        .inr ⟨_,.inl ⟨⟨F,hf,hl⟩,rfl⟩,ha⟩,empty,empty⟩
    obtain ⟨l,Q,hl,hq,h⟩ := line_component hf hl
    let U := A.filter (· ∈ l)
    have pu : Component U := .inl ⟨l,hl,fun _ h => (mem_filter.mp h).2⟩
    obtain ⟨V,W,hv,hw,hc,pv,pw⟩ := rest U Q hq
      (fun p hp => (h p (ha p hp)).imp_left (fun e => mem_filter.mpr ⟨hp,e⟩))
    exact ⟨U,V,W,filter_subset _ _,hv,hw,hc,pu,pv,pw⟩
  obtain ⟨Q,hq,h⟩ := residual F hn hf
  obtain ⟨V,W,hv,hw,hc,pv,pw⟩ := rest ∅ Q hq
    (fun p hp => .inr (h p (ha p hp)))
  exact ⟨∅,V,W,empty_subset _,hv,hw,hc,empty,pv,pw⟩

#print axioms Rechart.support
#print axioms pieces

end FrameGrid
end Orchard.RealRows.TheoremC
