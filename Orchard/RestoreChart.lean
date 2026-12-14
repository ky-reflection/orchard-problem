import Orchard.RestoreTransport
import Orchard.RestoreReal
import Orchard.StarProjection
import Mathlib.Data.Fintype.Sum

/-!
# Restoring a finite projective coset in a common real chart

The finite set of smooth projective points may contain labels at
infinity in the original chart. A simultaneous chart for that set
and the original configuration preserves all old triple and defect
counts. Their intersection consists exactly of the retained labels.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

open Homogeneous RealRows Restoration

variable {C : Curve} {S : Finset Point} {T : Finset (Pt C)} {u v : ℝ}

def place (u v : ℝ) (x : Pt C) := x.rep.affine u v

def readLabel (o : Pt C) (T : Finset (Pt C)) (u v : ℝ) (p : Point) : Pt C :=
  if h : ∃ x ∈ T, place u v x = p then h.choose else o

theorem restore_common_chart (S : Finset Point) (T : Finset (Pt C)) :
    ∃ u v : ℝ, (∀ p ∈ S, (lift p).den u v ≠ 0) ∧ (∀ x ∈ T, x.rep.den u v ≠ 0) := by
  let F : S ⊕ T → Homogeneous := Sum.elim (fun p => lift p.1) (fun x => x.1.rep)
  have hf : ∀ i, (F i).Valid := by
    rintro (p | x)
    · exact (normal_lift p.1).valid
    · exact x.1.normal.valid
  obtain ⟨u, v, h⟩ := exists_chart F hf
  exact ⟨u, v, fun p hp => h (.inl ⟨p,hp⟩), fun x hx => h (.inr ⟨x,hx⟩)⟩

section Placed

variable (ht : ∀ x ∈ T, x.rep.den u v ≠ 0)
include ht

theorem place_inj : Set.InjOn (place (C := C) u v) ↑T := by
  intro x hx y hy he
  obtain ⟨a, _, ha⟩ := (affine_eq_iff (ht _ hx) (ht _ hy)).mp he
  exact (Pt.eq_of_scale ha).symm

theorem read_place (o : Pt C) {x : Pt C} (hx : x ∈ T) :
    readLabel o T u v (place u v x) = x := by
  have he : ∃ y ∈ T, place u v y = place u v x := ⟨x,hx,rfl⟩
  rw [readLabel, dite_eq_left he]
  exact place_inj ht he.choose_spec.1 hx he.choose_spec.2

theorem placed_model (o : Pt C) (hm : Medial C) :
    letI := asGroup o hm
    GroupModel (T.image (place u v)) (star o o) (readLabel o T u v) := by
  let _ := asGroup o hm
  constructor
  · intro p hp q hq he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    rw [read_place ht o hx, read_place ht o hy] at he
    exact congrArg (place u v) he
  intro p q r hp hq hr hpq hrp hrq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  have hxy : x ≠ y := fun e => hpq (congrArg _ e)
  have hxz : x ≠ z := fun e => hrp (congrArg _ e.symm)
  have hyz : y ≠ z := fun e => hrq (congrArg _ e.symm)
  rw [read_place ht o hx, read_place ht o hy, read_place ht o hz, completion o hm,
    star_collinear hxy hxz hyz]
  exact collinear_affine_iff (ht _ hx) (ht _ hy) (ht _ hz)

theorem placed_full (o : Pt C) :
    (T.image (place u v)).image (readLabel o T u v) = T := by
  rw [image_image]
  refine Eq.trans ?_ (image_id (s := T))
  apply image_congr
  intro x hx
  exact read_place ht o hx

variable (hs : ∀ p ∈ S, (lift p).den u v ≠ 0)
include hs

theorem placed_inter (o : Pt C) :
    S.image (chartMap u v) ∩ T.image (place u v) =
      (retained (smoothSet S C.F) (label o) T).image (chartMap u v) := by
  ext p
  rw [mem_inter, mem_image, mem_image, mem_image]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩, x,hx,he⟩
    have heq := (affine_eq_iff (ht _ hx) (hs _ hq)).mp he
    have hw : q ∈ smoothSet S C.F := by
      by_contra hn
      exact exterior_independent (mem_sdiff.mpr ⟨hq,hn⟩) x heq
    obtain ⟨a,_,ha⟩ := heq
    rw [← label_rep o hw] at ha
    have hlabel := Pt.eq_of_scale ha
    exact ⟨q, mem_filter.mpr ⟨hw, hlabel.symm ▸ hx⟩, rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hw, ht'⟩ := mem_filter.mp hq
    refine ⟨⟨q,(mem_smoothSet.mp hw).1,rfl⟩, label o q, ht', ?_⟩
    rw [place, label_rep o hw]
    rfl

theorem placed_common (o : Pt C) :
    (S.image (chartMap u v) ∩ T.image (place u v)).image (readLabel o T u v) =
      (smoothSet S C.F).image (label o) ∩ T := by
  rw [placed_inter ht hs o, image_image, ← image_retained]
  apply image_congr
  intro p hp
  obtain ⟨hw, hp'⟩ := mem_filter.mp hp
  have he : chartMap u v p = place u v (label o p) := by
    rw [place, label_rep o hw]
    rfl
  rw [Function.comp_apply, he, read_place ht o hp']

theorem placed_witness (o : Pt C) (hm : Medial C) :
    letI := asGroup o hm
    Witness (S.image (chartMap u v)) (T.image (place u v)) (star o o)
      (readLabel o T u v) ((smoothSet S C.F).image (label o)) T (S \ smoothSet S C.F).card := by
  let _ := asGroup o hm
  refine ⟨placed_model ht o hm, placed_full ht o, placed_common ht hs o, ?_⟩
  rw [(chart_transport hs).size, (group_model o hm S).card_labels, Nat.add_comm,
    card_sdiff_add_card_eq_card (smoothSet_subset S C.F)]

end Placed

/-- Both types of restoration counts, with the actual smooth labels,
original defects, and number of triples. -/
theorem restore_counts (o : Pt C) (hm : Medial C) (hv : Violates S) (T : Finset (Pt C)) :
    letI := asGroup o hm
    let W := smoothSet S C.F
    let A := W.image (label o)
    let k := (S \ W).card
    CompletionClosed (star o o) T →
      RestoredCounts (star o o) A T k (triples S) ∧
      SpectrumCounts (star o o) A T k (labelledDefects S W (label o)) := by
  let _ := asGroup o hm
  intro W A k hc
  obtain ⟨u,v,hs,ht⟩ := restore_common_chart S T
  have hw := placed_witness ht hs o hm
  have h := chart_transport hs
  have hv' := h.violates hv
  have hq := hw.quarter hc hv'
  rw [h.triples_eq] at hq
  refine ⟨hq, hw.spectrum hc hv' ?_⟩
  rw [placed_inter ht hs o, h.defects_eq
    ((retained_subset _ _ _).trans (smoothSet_subset S C.F))]
  exact labelled_defects (group_model o hm S) T

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.placed_model
#print axioms Orchard.ProjectiveCubic.placed_inter
#print axioms Orchard.ProjectiveCubic.placed_witness
#print axioms Orchard.ProjectiveCubic.restore_counts
