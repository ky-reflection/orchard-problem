import Orchard.DualAntipode
import Orchard.GateLoad

/-!
# Antipodal symmetry of the directional expense

All names in the gate predicate are original points. Complementing a
chamber preserves these names and every side crossed in the test.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {p : Point} {l : Set Point}

theorem RightTri.antipode (h : RightTri S A p l) (ha : A ∈ chambers S) :
    RightTri S (S \ A) p l := by
  intro x hx he hm
  rw [antipode_sides ha] at hx
  rw [antipode_flip _ (sides_subset _ _ hx)]
  exact (h x hx he hm).antipode

theorem OuterStep.antipode (h : OuterStep S A p l) (ha : A ∈ chambers S) :
    OuterStep S (S \ A) p l := by
  intro x hx he hm y hy hp' hne u hu
  rw [antipode_sides ha] at hx hy
  obtain ⟨hg,ht⟩ := h x hx he hm y hy hp' hne u hu
  dsimp only
  rw [antipode_flip _ hu.p_mem,antipode_flip _ hu.r_mem]
  refine ⟨hg.antipode,?_⟩
  intro z hz hu' hy'
  rw [antipode_sides hg.1.1] at hz
  rw [antipode_flip _ (sides_subset _ _ hz)]
  exact (ht _ hz hu' hy').antipode

theorem Gate.antipode (h : Gate S A p l) (hp : p ∈ S) : Gate S (S \ A) p l := by
  obtain ⟨ha,hb,ht,ht',hu⟩ := h
  rw [Gate,antipode_flip _ hp]
  exact ⟨ha.antipode,hb.antipode,ht.antipode ha.1.1,ht'.antipode hb.1.1,hu.antipode ha.1.1⟩

theorem gate_antipode (ha : A ∈ chambers S) (hp : p ∈ S) (l : Set Point) :
    Gate S (S \ A) p l ↔ Gate S A p l := by
  refine ⟨fun h => ?_,fun h => h.antipode hp⟩
  have h' := h.antipode hp
  rwa [double_antipode ha] at h'

theorem good_antipode (ha : A ∈ chambers S) : Good S (S \ A) ↔ Good S A := by
  refine ⟨fun h => ?_,fun h => h.antipode⟩
  have h' := h.antipode
  rwa [double_antipode ha] at h'

theorem gateLoad_antipode (ha : A ∈ chambers S) (hp : p ∈ sides S A) :
    gateLoad S (S \ A) p = gateLoad S A p := by
  have hm := sides_subset _ _ hp
  simp only [gateLoad,antipode_flip A hm,good_antipode ha,good_antipode (flip_chamber hp),
    antipode_sides ha,gate_antipode ha hm]

def positiveSides (S : Finset Point) (p : Point) :=
  ((chambers S).filter fun A => p ∈ sides S A).filter fun A => p ∈ A

theorem positive_load (S : Finset Point) (p : Point) :
    2 * (∑ A ∈ positiveSides S p, gateLoad S A p) ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), gateLoad S A p := by
  let X := positiveSides S p
  let Y := X.image fun A => S \ A
  let T := (chambers S).filter (fun A => p ∈ sides S A)
  have ha {A} (h : A ∈ X) : A ∈ chambers S ∧ p ∈ sides S A := mem_filter.mp (mem_filter.mp h).1
  have hi : Set.InjOn (fun A => S \ A) ↑X := by
    intro A hA B hB he
    have he' : S \ (S \ A) = S \ (S \ B) := congrArg (fun Z => S \ Z) he
    rwa [double_antipode (ha hA).1,double_antipode (ha hB).1] at he'
  have hy : Y ⊆ T := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact mem_filter.mpr ⟨antipode_chamber (ha hB).1,antipode_side (ha hB).1 (ha hB).2⟩
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro A hA hY
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
    exact (mem_sdiff.mp (mem_filter.mp hA).2).2 (mem_filter.mp hB).2
  have hu : X ∪ Y ⊆ T := union_subset (filter_subset _ _) hy
  have hh : (∑ A ∈ X ∪ Y, gateLoad S A p) ≤ ∑ A ∈ T, gateLoad S A p :=
    sum_le_sum_of_subset hu
  have he : (∑ A ∈ Y, gateLoad S A p) = ∑ A ∈ X, gateLoad S A p := by
    rw [show Y = X.image (fun A => S \ A) from rfl,sum_image hi]
    exact sum_congr rfl fun _ h => gateLoad_antipode (ha h).1 (ha h).2
  rw [sum_union hd,he,← two_mul] at hh
  exact hh

end Orchard.Dual

#print axioms Orchard.Dual.gateLoad_antipode
#print axioms Orchard.Dual.positive_load
