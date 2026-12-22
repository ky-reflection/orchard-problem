import Orchard.StarGroup
import Orchard.Restore
import Orchard.Chord
import Orchard.Polar

/-!
# A common exterior-pencil bound for a smooth projective cubic

An interior chord paid at a point outside the smooth locus either is
tangent at a smooth endpoint, or is uniquely determined by that exterior
point and its completion. The completion may be at infinity.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

open Homogeneous (lift)
open RealRows

variable {C : Curve} {S : Finset Point} {p q E : Point}

theorem exterior_independent (hE : E ∈ S \ smoothSet S C.F) (r : Pt C) :
    ¬ r.rep.Proportional (lift E) := by
  rintro ⟨a, _, ha⟩
  have he := normal_unique (normal_lift E) r.normal ha
  have hz := r.zero
  have hs := r.smooth
  rw [← he, value_lift] at hz
  rw [← he] at hs
  exact (mem_sdiff.mp hE).2 (mem_smoothSet.mpr
    ⟨(mem_sdiff.mp hE).1, hz, (smooth_lift hz).mp hs⟩)

theorem tangent_of_star (o : Pt C) (hp : p ∈ smoothSet S C.F)
    (hq : q ∈ smoothSet S C.F) (hpq : p ≠ q)
    (h : star (label o p) (label o q) = label o p) :
    tangent C.F p = line p q := by
  have h₁ : label o p ≠ label o q := fun h' => hpq (label_inj o S hp hq h')
  have ha := congrArg (star (label o p)) h
  rw [star_star] at ha
  have hd := (star_tangent_iff h₁).mp ha.symm
  obtain ⟨_, hz, hs⟩ := mem_smoothSet.mp hp
  rw [label_rep o hp, label_rep o hq, D_lift, hz, mul_zero, add_zero] at hd
  exact (tangent_eq_line hs hpq).mpr hd

theorem exterior_control (o : Pt C) (hm : Medial C) (S : Finset Point) :
    letI := asGroup o hm
    ExteriorControl S (smoothSet S C.F) (star o o) (label o) := by
  let _ := asGroup o hm
  intro E he
  let T := (smoothSet S C.F).filter fun p => E ∈ tangent C.F p
  have ht : T.card ≤ 6 := tangent_card_le_six S C.full C.noLine
    (mem_sdiff.mp he).2 (mem_sdiff.mp he).1
  refine ⟨T.image (tangent C.F), card_image_le.trans ht,
    fun r => Homogeneous.chord E r.rep, ?_⟩
  intro p hp q hq hpq hE
  rw [completion o hm]
  by_cases h₁ : star (label o p) (label o q) = label o p
  · have ht := tangent_of_star o hp hq hpq h₁
    exact Or.inl (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ht.symm ▸ hE⟩, ht⟩)
  by_cases h₂ : star (label o p) (label o q) = label o q
  · have ht := tangent_of_star o hq hp hpq.symm ((star_comm _ _).trans h₂)
    rw [← line_unique (l := line p q) ⟨p,q,hpq,rfl⟩
      (right_mem_line _ _) (left_mem_line _ _) hpq.symm] at ht
    exact Or.inl (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, ht.symm ▸ hE⟩, ht⟩)
  refine Or.inr ⟨h₁,h₂,?_⟩
  let r := star (label o p) (label o q)
  have hline := (triple_star (label o p) (label o q)).line
  change Homogeneous.det (label o p).rep (label o q).rep r.rep = 0 at hline
  rw [label_rep o hp,label_rep o hq] at hline
  exact Homogeneous.chord_eq r.normal.valid (exterior_independent he r) hpq hE hline

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.exterior_independent
#print axioms Orchard.ProjectiveCubic.tangent_of_star
#print axioms Orchard.ProjectiveCubic.exterior_control
