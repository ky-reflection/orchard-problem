import Orchard.PencilLevel

/-!
# Local injectivity of the transverse projection

Two nearby points on one fibre would give a second small root
of the cubic on a transverse line. Factoring off the first point
leaves a quadratic whose constant term stays nonzero near the
centre. All estimates use local representatives.
-/

noncomputable section
open Filter Topology

namespace Orchard.ProjectiveCubic

open Homogeneous (det)

variable {K : Curve} {p q r : Pt K} {X Y : Homogeneous}

namespace Frame

variable (f : Frame p)

def quotient (X Y : Homogeneous) :=
  (f.den Y)^2 * D K.F X f.transverse +
    f.den Y * det X f.tangent Y * D K.F f.transverse X +
    (det X f.tangent Y)^2 * value K.F f.transverse

theorem quotient_ne : f.quotient p.rep p.rep ≠ 0 := by
  rw [quotient,det_repeat_outer]
  simpa using (mul_ne_zero (pow_ne_zero 2 f.delta_ne) f.transverse_ne :
    (f.den p.rep)^2 * D K.F p.rep f.transverse ≠ 0)

theorem align (hx : f.den X ≠ 0) (hy : f.den Y ≠ 0) (hl : f.level X = f.level Y) :
    Y.scale (f.den X) = comb X f.transverse (f.den Y) (det X f.tangent Y) := by
  rw [level,level,div_eq_div_iff hx hy,mul_assoc,mul_assoc] at hl
  have hz : det X Y f.transverse = 0 := by
    apply mul_left_cancel₀ f.delta_ne
    rw [← f.cross,mul_zero,mul_left_cancel₀ f.weight_ne hl,sub_self]
  have hd (L) := dot_det L X f.tangent f.transverse Y
  apply Homogeneous.ext
  · simpa [dot,comb,Homogeneous.scale,den,hz] using hd ⟨1,0,0⟩
  · simpa [dot,comb,Homogeneous.scale,den,hz] using hd ⟨0,1,0⟩
  · simpa [dot,comb,Homogeneous.scale,den,hz] using hd ⟨0,0,1⟩

theorem local_eq (hx : Represents q X) (hy : Represents r Y)
    (hd : f.den X ≠ 0) (he : f.den Y ≠ 0) (hn : f.quotient X Y ≠ 0)
    (hl : f.level q.rep = f.level r.rep) : q = r := by
  rw [← f.level_rep hx,← f.level_rep hy] at hl
  have hr := hy.scale hd
  rw [f.align hd he hl] at hr
  have hv := hr.zero
  rw [value_comb,hx.zero] at hv
  have hz : det X f.tangent Y = 0 := by
    apply mul_right_cancel₀ hn
    unfold quotient
    linear_combination hv
  rw [hz,comb_zero_right] at hr
  exact (hx.scale he).unique hr

variable {ι : Type*} {l : Filter ι} {x y : ι → Pt K}

theorem den_eventually (h : PointLimit x l p) :
    ∀ᶠ i in l, f.den (x i).rep ≠ 0 := by
  obtain ⟨X,hx,hr⟩ := h
  have hd := (hx.determinant (approaches_const f.tangent)
    (approaches_const f.transverse)).eventually_ne f.delta_ne
  filter_upwards [hd,hr] with i hi he
  exact (f.den_rep he).mp hi

theorem flux_eventually (h : PointLimit x l p) :
    ∀ᶠ i in l, 0 < f.flux (x i).rep :=
  (f.flux_limit h f.delta_ne).eventually (lt_mem_nhds f.flux_self)

theorem local_injective (hx : PointLimit x l p) (hy : PointLimit y l p) :
    ∀ᶠ i in l, f.level (x i).rep = f.level (y i).rep → x i = y i := by
  obtain ⟨X,hx,hr⟩ := hx
  obtain ⟨Y,hy,hs⟩ := hy
  have hu := approaches_const (l := l) f.tangent
  have ht := approaches_const (l := l) f.transverse
  have hdx := hx.determinant hu ht
  have hdy := hy.determinant hu ht
  have hb := hx.determinant hu hy
  have hv := ((((hdy.pow 2).mul (hx.polar ht K.F)).add
    ((hdy.mul hb).mul (ht.polar hx K.F))).add
    ((hb.pow 2).mul (ht.cubic K.F))).eventually_ne f.quotient_ne
  filter_upwards [hr,hs,hdx.eventually_ne f.delta_ne,hdy.eventually_ne f.delta_ne,hv]
    with i hi hj hd he hn
  exact f.local_eq hi hj hd he hn

end Frame

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {x : ι → Pt K}

theorem PointLimit.along (h : PointLimit x l p) {g : κ → ι} (hg : Tendsto g m l) :
    PointLimit (x ∘ g) m p := by
  obtain ⟨X,hx,he⟩ := h
  exact ⟨X ∘ g,⟨hx.x.comp hg,hx.y.comp hg,hx.z.comp hg⟩,hg.eventually he⟩

theorem Frame.local_rectangle (f : Frame p) {y : ι → Pt K}
    (hx : PointLimit x l p) (hy : PointLimit y l p) :
    ∃ u ∈ l, ∀ i ∈ u, ∀ j ∈ u, f.level (x i).rep = f.level (y j).rep → x i = y j := by
  have he : {z : ι × ι | f.level (x z.1).rep = f.level (y z.2).rep →
      x z.1 = y z.2} ∈ l ×ˢ l := f.local_injective
    (hx.along (tendsto_fst : Tendsto Prod.fst (l ×ˢ l) l))
    (hy.along (tendsto_snd : Tendsto Prod.snd (l ×ˢ l) l))
  obtain ⟨u,hu,v,hv,hsub⟩ := mem_prod_iff.mp he
  refine ⟨u ∩ v,inter_mem hu hv,?_⟩
  intro i hi j hj
  exact @hsub (i,j) ⟨hi.1,hj.2⟩

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Frame.local_eq
#print axioms Orchard.ProjectiveCubic.Frame.local_injective
#print axioms Orchard.ProjectiveCubic.Frame.local_rectangle
