import Orchard.MutualCount
import Orchard.MutualRun
import Orchard.CrossHeight

/-!
# The mutual graph on labelled real strips

A crossing supplies the same unordered step and the same third
point in both directions. The colours of the two occurrences
therefore differ. Pivots can be repeated and the strips may overlap.
Only the ordered point pairs are counted without multiplicity.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

namespace Mutual

def fallback {G : Type*} (_ : G) (x y _ : G) : ℤ :=
  if WellOrderingRel x y then 0 else 1

theorem fallback_proper {G : Type*} : proper (fallback (G := G)) := by
  intro h x y z hne
  unfold fallback
  rcases trichotomous_of WellOrderingRel x y with h|h|h
  · rw [ite_eq_left h,ite_eq_right (asymm_of WellOrderingRel h)]
    decide
  · exact False.elim (hne h)
  rw [ite_eq_right (asymm_of WellOrderingRel h),ite_eq_left h]
  decide

end Mutual

namespace RealRows

open Mutual
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q : Point}
  {g : Point → G} {κ : G} {d e : Run} {aux : G → G → G → G → ℤ}

def Run.NoTwin (d : Run) (W : Finset Point) (g : Point → G) (p : Point) : Prop :=
  let A := W.image g
  let h := d.heading p g
  ∀ i, i < d.m →
    ¬double A h (g p) (g (d.q i)) (g (d.r i)) ∧
    ¬double A h (g p) (g (d.r i)) (g (d.q i))

def Run.Consistent (d : Run) (W : Finset Point) (g : Point → G)
    (aux : G → G → G → G → ℤ) (p : Point) : Prop :=
  d.agrees W g aux p ∧ d.flip.agrees W g aux p

def Reciprocal (S : Finset Point) (L : Finset (Point × Run)) (z : Point × Point) : Prop :=
  ∃ d e, (z.1,d) ∈ L ∧ (z.2,e) ∈ L ∧ d.Inside S z.1 z.2 ∧ e.Inside S z.2 z.1

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem consistent_of_noTwin (ha : d.NoTwin W g p) (aux : G → G → G → G → ℤ) :
    d.Consistent W g aux p := by
  constructor
  · intro i hi he
    exact False.elim ((ha i (by omega)).1 he)
  intro i hi he
  rw [h.flip_heading] at he
  exact False.elim ((ha i (show i < d.flip.m by omega)).2 he)

theorem inside_colour (hc : d.Consistent W g aux p) (hd : d.Inside S p q) :
    ∃ a i, Labelled S W κ g p a ∧ Interior S p q a i ∧
      d.colour W g aux p =
        slot (W.image g) (a.heading p g) aux (g p) (g q) (g (a.r (i+1))) := by
  obtain ⟨b,i,hi⟩ := hd
  cases b
  · change Interior S p q d i at hi
    have hb := hi.bound
    refine ⟨d,i,h,hi,?_⟩
    rw [← hi.partner]
    exact h.colour_const hc.1 hc.2 (by omega)
  change Interior S p q d.flip i at hi
  have hb := hi.bound
  refine ⟨d.flip,i,h.flip,hi,?_⟩
  rw [← hi.partner,← h.flip_colour aux]
  exact h.flip.colour_const hc.2 (by rw [Run.flip_flip]; exact hc.1) (by omega)

theorem mutual_ne (h' : Labelled S W κ g q e) (hs : Spans S)
    (hd : d.Inside S p q) (he : e.Inside S q p)
    (hu : proper aux) (hc : d.Consistent W g aux p) (hc' : e.Consistent W g aux q) :
    d.colour W g aux p ≠ e.colour W g aux q := by
  obtain ⟨a,i,ha,hi,h₁⟩ := h.inside_colour hc hd
  obtain ⟨b,j,hb,hj,h₂⟩ := h'.inside_colour hc' he
  have ht : b.heading q g = a.heading p g := by
    unfold Run.heading
    rcases ha.transverse_step hs hi hj with hh|hh
    · rw [hh]
    rw [hh,step_neg]
  have hr := hi.regular.unique hj.regular.swap
  have hn : g p ≠ g q := fun heq => hi.regular.pq (h.model.inj h.pivot h'.pivot heq)
  rw [h₁,h₂,ht,hr]
  exact slot_ne hn (fun _ => hu _ _ _ _ hn)

end Labelled

theorem mutual_bound_with (hs : Spans S) (L : Finset (Point × Run))
    (E : Finset (Point × Point)) (hl : ∀ u ∈ L, Labelled S W κ g u.1 u.2)
    (hm : ∀ z ∈ E, Reciprocal S L z)
    (hu : proper aux) (hc : ∀ u ∈ L, u.2.Consistent W g aux u.1) :
    3*E.card ≤ 2*W.card*L.card := by
  refine Mutual.count W L E Prod.fst (fun u => u.2.colour W g aux u.1)
    (fun u h => (hl u h).pivot) (fun u _ => slot_range _ _ _ _ _ _) ?_
  intro z hz
  obtain ⟨d,e,hd,he,ht,ht'⟩ := hm z hz
  exact ⟨_,hd,_,he,rfl,rfl,(hl _ hd).mutual_ne (hl _ he) hs ht ht' hu (hc _ hd) (hc _ he)⟩

theorem mutual_bound_open (hs : Spans S) (L : Finset (Point × Run))
    (E : Finset (Point × Point)) (hl : ∀ u ∈ L, Labelled S W κ g u.1 u.2)
    (hm : ∀ z ∈ E, Reciprocal S L z)
    (hn : ∀ u ∈ L, u.2.NoTwin W g u.1) :
    3*E.card ≤ 2*W.card*L.card :=
  mutual_bound_with hs L E hl hm fallback_proper
    (fun u h => (hl u h).consistent_of_noTwin (hn u h) _)

end RealRows
end Orchard

#print axioms Orchard.RealRows.Labelled.mutual_ne
#print axioms Orchard.RealRows.mutual_bound_with
#print axioms Orchard.RealRows.mutual_bound_open
