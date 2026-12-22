import Orchard.PencilLength
import Orchard.PencilSpeed

/-!
# The distance identity for a gap in the pencil

The two extreme roots travel in the same orientation. The other
root travels in the opposite orientation, so the absolute speeds
satisfy the sum identity as well as the ratio needed in a gap.
-/

noncomputable section
open Set

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} (p : PencilAxes K) {t x y z : ℝ}

theorem abs_relations (h : p.profile.Three t x y z) :
    (y-x)*|p.speed t x| = (z-y)*|p.speed t z| ∧
      |p.speed t x|+|p.speed t z|=|p.speed t y| := by
  obtain ⟨hz,he,hs⟩ := p.branch_relations h
  have ha := sub_pos.mpr h.xy
  have hb := sub_pos.mpr h.yz
  constructor
  · have hh := congrArg abs he
    rwa [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb] at hh
  rcases hz.lt_or_gt with hn|hn
  · have hx : p.speed t x < 0 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      rw [mul_zero,he]
      exact mul_neg_of_pos_of_neg hb hn
    have hy : 0 < p.speed t y := by linarith only [hs,hx,hn]
    rw [abs_of_neg hx,abs_of_neg hn,abs_of_pos hy]
    linarith only [hs]
  have hx : 0 < p.speed t x := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [mul_zero,he]
    exact mul_pos hb hn
  have hy : p.speed t y < 0 := by linarith only [hs,hx,hn]
  rw [abs_of_pos hx,abs_of_pos hn,abs_of_neg hy]
  linarith only [hs]

variable {a b δ : ℝ} {i j k : ℕ} {l m r : ℝ → ℝ}

theorem distances (h : ∀ t ∈ Ioo a b, p.profile.Three t (l t) (m t) (r t))
    (hab : a < b) (hδ : 0 < δ) (hi : 0 < j)
    (f : ArcLength (fun t => p.speed t (l t)) a b δ i)
    (g : ArcLength (fun t => p.speed t (r t)) a b δ j)
    (q : ArcLength (fun t => p.speed t (m t)) a b δ k) :
    Nonempty (p.profile.Gap i j a b) ∧ i+j=k := by
  refine ⟨⟨⟨hab,f.F,g.F,(fun t => |p.speed t (l t)|),(fun t => |p.speed t (r t)|),
    f.cont,g.cont,f.deriv,g.deriv,?_,?_,?_⟩⟩,
    f.add g q hab hδ (fun t ht => (p.abs_relations (h _ ht)).2)⟩
  · rw [f.increment,g.increment,mul_left_comm]
  · rw [g.increment]
    positivity
  intro t ht
  have ht' := h _ ht
  exact ⟨_,_,_,ht',abs_ne_zero.mpr (p.branch_relations ht').1,(p.abs_relations ht').1⟩

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.abs_relations
#print axioms Orchard.ProjectiveCubic.PencilAxes.distances
