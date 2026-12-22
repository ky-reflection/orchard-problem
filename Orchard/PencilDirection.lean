import Orchard.PencilCut
import Orchard.GridReal

/-!
# Matching affine pencil directions with real parameters

The centre is affine while the grid sites can lie at infinity.
Collinearity with the centre is equivalent to equality of the
affine chords. A chart omitting an unmarked direction therefore
accounts for every marked affine chord.
-/

noncomputable section
open scoped Classical

namespace Orchard.ProjectiveCubic.PencilAxes

open Homogeneous (det lift chord chordPoint)

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)} {E : Point}
  {r q : Pt K} {X Y : Homogeneous}

theorem chord_det (E : Point) (X Y : Homogeneous) :
    det (lift E) (lift (chordPoint E X)) Y = det X Y (lift E) := by
  dsimp only [det,lift,chordPoint]
  ring

theorem direction_det (he : gridDirection E r = gridDirection E q) :
    det r.rep q.rep (lift E) = 0 := by
  rw [← chord_det,← Homogeneous.chordPoint_mem_iff (left_mem_line E _)]
  change chordPoint E q.rep ∈ gridDirection E r
  rw [he]
  exact right_mem_line _ _

theorem unaligned (he : p.E = lift E) (r : Pt K) : ¬r.rep.Proportional (lift E) := by
  rintro ⟨c,_,hc⟩
  rw [← he] at hc
  exact (p.independent r).symm.ne_scaled c hc

theorem den_zero (he : det r.rep q.rep p.E = 0) (hz : p.den r.rep = 0) :
    p.den q.rep = 0 := by
  have h₁ : det r.rep p.E q.rep = 0 := by rw [det_cycle,det_flip,← det_cycle,he,neg_zero]
  obtain ⟨a,b,hh⟩ := (p.independent r).span h₁
  unfold den at hz ⊢
  rw [hh,det_comb,hz,det_repeat_outer]
  ring

theorem param_equal (he : det r.rep q.rep p.E = 0)
    (hr : p.den r.rep ≠ 0) (hq : p.den q.rep ≠ 0) : p.param r.rep = p.param q.rep := by
  have hh : det p.U q.rep p.E * p.den r.rep - det p.U r.rep p.E * p.den q.rep =
      det p.U p.V p.E * det r.rep q.rep p.E := by
    dsimp only [den,det]
    ring1
  rw [he,mul_zero,sub_eq_zero] at hh
  exact (div_eq_div_iff hr hq).mpr hh.symm

theorem axis_chord (he : p.E = lift E) (hr : p.den r.rep ≠ 0) :
    chord E (p.axis (p.param r.rep)) = gridDirection E r := by
  let X := p.axis (p.param r.rep)
  have hd : det X p.V p.E ≠ 0 := by
    unfold X axis
    rw [det_comb,det_repeat,mul_zero,add_zero,one_mul]
    exact p.base
  have hn : ¬X.Proportional (lift E) := by
    rintro ⟨c,_,hc⟩
    rw [← he] at hc
    exact hd (by rw [hc,det_scale_left,det_repeat_outer,mul_zero])
  apply Homogeneous.chord_eq r.normal.valid (unaligned he r)
    (Homogeneous.chordPoint_ne (det_valid hd) hn) (left_mem_line E _)
  rw [chord_det,← he]
  unfold X axis
  rw [det_comb,det_flip p.V,param,one_mul,mul_neg,← sub_eq_add_neg,
    show det r.rep p.V p.E = p.den r.rep from rfl,div_mul_cancel₀ _ hr,sub_self]

def marks (p : PencilAxes K) (P : Finset (Pt K)) : Finset ℝ :=
  (P.image fun r => p.param r.rep).filter (p.Marked P)

theorem marks_cover (h : p.Clear P) (he : p.E = lift E) :
    (gridDirections P (gridDirection E)).card ≤ (p.marks P).card := by
  apply le_trans _ (Finset.card_image_le (s := p.marks P) (f := fun t => chord E (p.axis t)))
  apply Finset.card_le_card
  intro l hl
  obtain ⟨r,hr,q,hq,hne,he₁,he₂⟩ := mem_gridDirections.mp hl
  have hd := direction_det (he₁.trans he₂.symm)
  rw [← he] at hd
  have hr' : p.den r.rep ≠ 0 := fun hz => h r hr q hq hne hz (den_zero hd hz)
  have hq' : p.den q.rep ≠ 0 := by
    intro hz
    exact hr' (den_zero (r := q) (q := r) (by rw [det_flip,hd,neg_zero]) hz)
  have ht := param_equal hd hr' hq'
  exact Finset.mem_image.mpr ⟨p.param r.rep,Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ hr,p.marked_pair hr hq hne hr' hq' rfl ht.symm⟩,
    (axis_chord he hr').trans he₁⟩

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.axis_chord
#print axioms Orchard.ProjectiveCubic.PencilAxes.marks_cover
