import Orchard.DualMass

/-!
# Leaving the initial failures

The two sides meeting at a nonregular vertex of a triangle both lead
to further failures. At most the opposite side can reach the first
layer of good triangles.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (highPoints highPoints_bound)

variable {S A : Finset Point} {p q : Point}

theorem Tri.adjacent_regular (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hne : p ≠ q) (hg : Good S (flip A p)) : (pointsOn S (line p q)).card = 3 := by
  obtain ⟨x,hx,he⟩ : ∃ x, Weak S A x ∧ ∀ t, val t x = 0 ↔ t ∈ line p q := by
    rcases h.vertex hp hq hne with hw|hw
    · exact ⟨_,hw,fun _ => cross_zero⟩
    · exact ⟨_,hw,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  have hp' := (he p).mpr (left_mem_line _ _)
  obtain ⟨t,ht,htp,ht'⟩ := second_side hg.1.1 (hx.flip hp') hp'
    ((he q).mpr (right_mem_line _ _)) hne.symm (sides_subset _ _ hq)
  rw [line_unique (l := line p q) ⟨p,q,hne,rfl⟩ (left_mem_line _ _) ((he t).mp ht') htp.symm]
  exact hg.2 p (flip_side hp) t ht htp.symm

theorem good_of_forward (hp : p ∈ forward S A 0) : Good S (flip A p) := by
  obtain ⟨hs,hn⟩ := mem_filter.mp hp
  by_contra he
  exact hn (mem_filter.mpr ⟨flip_chamber hs,he⟩)

theorem one_exit (ha : A ∈ broken S 0) : (forward S A 0).card ≤ 1 := by
  obtain ⟨hm,ht⟩ := mem_filter.mp ha
  have hn : ¬ Good S A := (mem_filter.mp hm).2
  unfold Good at hn
  push Not at hn
  obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hn ht
  have he := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hpq.symm
  have h₁ : p ∉ forward S A 0 := fun h => hbad (ht.adjacent_regular hp hq hpq (good_of_forward h))
  have h₂ : q ∉ forward S A 0 := fun h => hbad (by
    rw [he]
    exact ht.adjacent_regular hq hp hpq.symm (good_of_forward h))
  have hs : forward S A 0 ⊆ ((sides S A).erase p).erase q := by
    intro t ht
    exact mem_erase.mpr ⟨fun h => h₂ (h ▸ ht),mem_erase.mpr
      ⟨fun h => h₁ (h ▸ ht),(mem_filter.mp ht).1⟩⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp,ht.2] at this
  exact this

theorem first_layer (h : Spans S) :
    (layer S 0).card ≤ badCorners S + (broken S 0).card := by
  have hs : layer S 0 ⊆ (failed S 0).biUnion fun A => (forward S A 0).image (flip A) := by
    intro A ha
    obtain ⟨p,hp,hb⟩ := (layer_cases ha).2
    refine mem_biUnion.mpr ⟨_,hb,mem_image.mpr ⟨p,mem_filter.mpr ⟨flip_side hp,?_⟩,flip_flip A p⟩⟩
    rw [flip_flip]
    exact (mem_sdiff.mp ha).2
  have hu : (layer S 0).card ≤ ∑ A ∈ failed S 0, (forward S A 0).card :=
    (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have ha : ∑ A ∈ failed S 0, (forward S A 0).card + 2 * (broken S 0).card ≤ cost S 0 := by
    conv => lhs; rhs; rhs; rw [broken,card_eq_sum_ones,sum_filter]
    rw [mul_sum,← sum_add_distrib,cost]
    apply sum_le_sum
    intro A hm
    by_cases ht : Tri S A
    · have hh := one_exit (mem_filter.mpr ⟨hm,ht⟩)
      rw [ite_eq_left ht,ht.2]
      omega
    · rw [ite_eq_right ht,mul_zero,add_zero]
      exact card_filter_le _ _
  rw [cost_eq h] at ha
  omega

theorem refined_three (h : Spans S) :
    cost S 3 + 408 * (highPoints S).card ≤ 368 * defects S := by
  have := corner_bound h
  have := broken_mass S
  have := mass_le S
  have := highPoints_bound S
  have := first_layer h
  have h₁ : (layer S 1).card ≤ (layer S 0).card * 2 := layer_succ S 0
  have h₂ : (layer S 2).card ≤ (layer S 1).card * 2 := layer_succ S 1
  rw [cost_succ,cost_succ,cost_succ,cost_eq h]
  unfold defects
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Tri.adjacent_regular
#print axioms Orchard.Dual.one_exit
#print axioms Orchard.Dual.first_layer
#print axioms Orchard.Dual.refined_three
