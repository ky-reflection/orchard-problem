import Orchard.CubicStar
import Orchard.RealRows
import Orchard.GroupModel

/-!
# From the medial law to the group of smooth points

The identity is an arbitrary smooth real point. It need not be a flex.
The fixed collinear sum is the third point on its tangent. The medial
law for the chord and tangent operation is an explicit input here.
-/

noncomputable section
open scoped Classical

namespace Orchard.ProjectiveCubic

open Homogeneous (lift det)
open RealRows (smoothSet mem_smoothSet)

def Medial (C : Curve) : Prop := ∀ a b c d : Pt C,
  star (star a b) (star c d) = star (star a c) (star b d)

variable {C : Curve} {p q r : Pt C}

def plus (o p q : Pt C) : Pt C := star o (star p q)

theorem plus_zero (o p : Pt C) : plus o p o = p := by
  rw [plus, star_comm p o, star_star]

theorem zero_plus (o p : Pt C) : plus o o p = p := star_star o p

theorem plus_medial (hm : Medial C) (o a b c d : Pt C) :
    plus o (plus o a b) (plus o c d) = plus o (plus o a c) (plus o b d) := by
  unfold plus
  rw [hm o (star a b) o (star c d), hm o (star a c) o (star b d), hm a b c d]

theorem plus_assoc (hm : Medial C) (o a b c : Pt C) :
    plus o (plus o a b) c = plus o a (plus o b c) := by
  simpa only [zero_plus, plus_zero] using plus_medial hm o a b o c

@[instance_reducible] def asGroup (o : Pt C) (hm : Medial C) : AddCommGroup (Pt C) :=
  letI : Add (Pt C) := ⟨plus o⟩
  letI : Zero (Pt C) := ⟨o⟩
  letI : Neg (Pt C) := ⟨fun x => star x (star o o)⟩
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := plus_assoc hm o
    add_comm := fun x y => congrArg (star o) (star_comm x y)
    add_zero := plus_zero o
    zero_add := zero_plus o
    neg_add_cancel := by
      intro x
      change star o (star (star x (star o o)) x) = o
      rw [star_comm _ x, star_star, star_star] }

theorem completion (o : Pt C) (hm : Medial C) (p q : Pt C) :
    letI := asGroup o hm
    star o o - (p + q) = star p q := by
  let _ := asGroup o hm
  rw [sub_eq_iff_eq_add]
  change star o o = star o (star (star p q) (star o (star p q)))
  rw [star_comm o (star p q), star_star]

theorem twice_iff (o : Pt C) (hm : Medial C) (p r : Pt C) :
    letI := asGroup o hm
    (2 : ℕ) • p = r ↔ star p p = star o r := by
  let _ := asGroup o hm
  rw [two_nsmul]
  change star o (star p p) = r ↔ _
  exact ⟨fun he => by rw [← he, star_star], fun he => by rw [he, star_star]⟩

/-- Values away from the smooth locus are irrelevant to the model. -/
def label (o : Pt C) (p : Point) : Pt C :=
  if h : C.F.value p.1 p.2 = 0 ∧ C.F.smooth p then affinePoint C p h.1 h.2 else o

theorem label_rep (o : Pt C) {S : Finset Point} {p : Point}
    (hp : p ∈ smoothSet S C.F) : (label o p).rep = lift p := by
  rw [label, dite_eq_left (mem_smoothSet.mp hp).2]
  rfl

theorem label_inj (o : Pt C) (S : Finset Point) :
    Set.InjOn (label o) ↑(smoothSet S C.F) := by
  intro p hp q hq he
  have hh := congrArg Pt.rep he
  rw [label_rep o hp, label_rep o hq] at hh
  exact Prod.ext (congrArg Homogeneous.x hh) (congrArg Homogeneous.y hh)

theorem group_model (o : Pt C) (hm : Medial C) (S : Finset Point) :
    letI := asGroup o hm
    GroupModel (smoothSet S C.F) (star o o) (label o) := by
  let _ := asGroup o hm
  refine ⟨label_inj o S, ?_⟩
  intro p q r hp hq hr hpq hrp hrq
  have hpq' : label o p ≠ label o q := fun e => hpq (label_inj o S hp hq e)
  have hpr' : label o p ≠ label o r := fun e => hrp (label_inj o S hr hp e.symm)
  have hqr' : label o q ≠ label o r := fun e => hrq (label_inj o S hr hq e.symm)
  rw [completion o hm, star_collinear hpq' hpr' hqr', label_rep o hp, label_rep o hq,
    label_rep o hr, Homogeneous.det_lift, sub_eq_zero]
  rfl

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.plus_assoc
#print axioms Orchard.ProjectiveCubic.completion
#print axioms Orchard.ProjectiveCubic.group_model
