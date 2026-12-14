import Orchard.DualErrors

/-!
# Neighbourhoods of failed chambers

The first layer is reached through the sides of the initial failures.
A new triangle already has a way back and has at most two outward
crossings, even when it can be reached by several routes.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def layer (S : Finset Point) (d : ℕ) := failed S (d+1) \ failed S d

def forward (S A : Finset Point) (d : ℕ) :=
  (sides S A).filter fun p => flip A p ∉ failed S d

variable {S A : Finset Point} {d : ℕ}

theorem failed_mono (S : Finset Point) (d : ℕ) : failed S d ⊆ failed S (d+1) := by
  intro A h
  obtain ⟨ha,hn⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ha,fun h => hn h.drop⟩

theorem layer_cases (h : A ∈ layer S d) :
    Patch S A d ∧ ∃ p ∈ sides S A, flip A p ∈ failed S d := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp h
  obtain ⟨ha,hf⟩ := mem_filter.mp ha
  have hh : Patch S A d := by
    by_contra he
    exact hn (mem_filter.mpr ⟨ha,he⟩)
  refine ⟨hh,?_⟩
  by_contra! ht
  apply hf
  refine ⟨hh.good,?_⟩
  intro p hp
  by_contra he
  exact ht p hp (mem_filter.mpr ⟨flip_chamber hp,he⟩)

theorem cost_succ (S : Finset Point) (d : ℕ) :
    cost S (d+1) = cost S d + (layer S d).card * 3 := by
  have he : ∑ A ∈ layer S d, (sides S A).card = (layer S d).card * 3 :=
    sum_const_nat fun _ ha => (layer_cases ha).1.tri.2
  rw [← he,add_comm (cost S d),cost,cost,layer,sum_sdiff (failed_mono S d)]

theorem layer_zero (S : Finset Point) : (layer S 0).card ≤ cost S 0 := by
  have hs : layer S 0 ⊆ (failed S 0).biUnion fun A => (sides S A).image (flip A) := by
    intro A ha
    obtain ⟨p,hp,hb⟩ := (layer_cases ha).2
    exact mem_biUnion.mpr ⟨_,hb,mem_image.mpr ⟨p,flip_side hp,flip_flip A p⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem forward_le (h : A ∈ layer S d) : (forward S A d).card ≤ 2 := by
  obtain ⟨ht,p,hp,he⟩ := layer_cases h
  have hs : forward S A d ⊆ (sides S A).erase p := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ he),hq⟩
  have := card_le_card hs
  rw [card_erase_of_mem hp,ht.tri.2] at this
  exact this

theorem layer_succ (S : Finset Point) (d : ℕ) :
    (layer S (d+1)).card ≤ (layer S d).card * 2 := by
  have hs : layer S (d+1) ⊆ (layer S d).biUnion fun A => (forward S A d).image (flip A) := by
    intro A ha
    obtain ⟨ht,p,hp,hb⟩ := layer_cases ha
    have hb' : flip A p ∈ layer S d :=
      mem_sdiff.mpr ⟨hb,fun hn => (mem_filter.mp hn).2 (ht.cross hp)⟩
    refine mem_biUnion.mpr ⟨_,hb',mem_image.mpr ⟨p,mem_filter.mpr ⟨flip_side hp,?_⟩,flip_flip A p⟩⟩
    rw [flip_flip]
    exact fun hn => (mem_filter.mp hn).2 ht.drop
  rw [← sum_const_nat (s := layer S d) (f := fun _ => 2) (fun _ _ => rfl)]
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ ha =>
    card_image_le.trans (forward_le ha)))

theorem cost_three (h : Spans S) : cost S 3 ≤ 704 * defects S := by
  have := cost_zero h
  have := layer_zero S
  have h₁ : (layer S 1).card ≤ (layer S 0).card * 2 := layer_succ S 0
  have h₂ : (layer S 2).card ≤ (layer S 1).card * 2 := layer_succ S 1
  rw [cost_succ,cost_succ,cost_succ]
  omega

end Orchard.Dual

#print axioms Orchard.Dual.cost_succ
#print axioms Orchard.Dual.layer_zero
#print axioms Orchard.Dual.layer_succ
#print axioms Orchard.Dual.cost_three
