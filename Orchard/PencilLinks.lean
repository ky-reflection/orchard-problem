import Orchard.PencilGaps

/-!
# Consecutive links of a finite set of real marks

The projections from links to their first and last marks are both
injective. Distinct open links are disjoint, and a nonempty finite
set has one fewer link than marks.
-/

noncomputable section
open scoped Classical
open Finset
open Set (InjOn)

namespace Orchard

def pencilLinks (T : Finset ℝ) : Finset (ℝ × ℝ) :=
  (T ×ˢ T).filter fun e => e.1 < e.2 ∧ ∀ t ∈ T, t ∉ Set.Ioo e.1 e.2

variable {T : Finset ℝ} {e f : ℝ × ℝ}

@[simp] theorem mem_pencilLinks :
    e ∈ pencilLinks T ↔ e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 < e.2 ∧ ∀ t ∈ T, t ∉ Set.Ioo e.1 e.2 := by
  simp only [pencilLinks,mem_filter,mem_product,and_assoc]

namespace pencilLinks

theorem first_inj (T : Finset ℝ) : InjOn Prod.fst (pencilLinks T : Set (ℝ × ℝ)) := by
  intro e he f hf h
  obtain ⟨_,he',hle,hn⟩ := mem_pencilLinks.mp he
  obtain ⟨_,hf',hlf,hm⟩ := mem_pencilLinks.mp hf
  change e.1 = f.1 at h
  rw [h] at hle hn
  apply Prod.ext h
  exact le_antisymm (le_of_not_gt fun hh => hn _ hf' ⟨hlf,hh⟩)
    (le_of_not_gt fun hh => hm _ he' ⟨hle,hh⟩)

theorem last_inj (T : Finset ℝ) : InjOn Prod.snd (pencilLinks T : Set (ℝ × ℝ)) := by
  intro e he f hf h
  obtain ⟨he',_,hle,hn⟩ := mem_pencilLinks.mp he
  obtain ⟨hf',_,hlf,hm⟩ := mem_pencilLinks.mp hf
  change e.2 = f.2 at h
  rw [h] at hle hn
  exact Prod.ext (le_antisymm (le_of_not_gt fun hh => hm _ he' ⟨hh,hle⟩)
    (le_of_not_gt fun hh => hn _ hf' ⟨hh,hlf⟩)) h

theorem ordered (he : e ∈ pencilLinks T) (hf : f ∈ pencilLinks T) (h : e.1 < f.1) :
    e.2 ≤ f.1 :=
  le_of_not_gt fun hh => (mem_pencilLinks.mp he).2.2.2 _ (mem_pencilLinks.mp hf).1 ⟨h,hh⟩

theorem disjoint (he : e ∈ pencilLinks T) (hf : f ∈ pencilLinks T) (h : e ≠ f) :
    Disjoint (Set.Ioo e.1 e.2) (Set.Ioo f.1 f.2) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases lt_or_gt_of_ne (show e.1 ≠ f.1 from fun heq => h (first_inj T he hf heq)) with hl|hl
  · exact ht'.1.not_ge (ht.2.le.trans (ordered he hf hl))
  exact ht.1.not_ge (ht'.2.le.trans (ordered hf he hl))

theorem cardinal (hT : T.Nonempty) : (pencilLinks T).card + 1 = T.card := by
  have he : (pencilLinks T).image Prod.fst = T.erase (T.max' hT) := by
    ext t
    rw [Finset.mem_image,mem_erase]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨hu,hv,hl,_⟩ := mem_pencilLinks.mp he
      exact ⟨(hl.trans_le (T.le_max' _ hv)).ne,hu⟩
    rintro ⟨hne,ht⟩
    let U := T.filter (t < ·)
    have hu : U.Nonempty := ⟨_,mem_filter.mpr ⟨T.max'_mem hT,(T.le_max' _ ht).lt_of_ne hne⟩⟩
    obtain ⟨hv,hl⟩ := mem_filter.mp (U.min'_mem hu)
    refine ⟨(t,U.min' hu),mem_pencilLinks.mpr ⟨ht,hv,hl,?_⟩,rfl⟩
    intro u hu' hi
    exact hi.2.not_ge (U.min'_le _ (mem_filter.mpr ⟨hu',hi.1⟩))
  have hh := congrArg Finset.card he
  rw [card_image_of_injOn (first_inj T),card_erase_of_mem (T.max'_mem hT)] at hh
  have := Finset.card_pos.mpr hT
  omega

theorem three_ordered {S : Finset (ℝ × ℝ)} (hs : S ⊆ pencilLinks T) (hc : 2 < S.card) :
    ∃ e ∈ S, ∃ f ∈ S, ∃ g ∈ S, e.2 ≤ f.1 ∧ f.2 ≤ g.1 := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e,he,hmin⟩ := S.exists_min_image Prod.fst hn
  obtain ⟨g,hg,hmax⟩ := S.exists_max_image Prod.fst hn
  have hh : ¬ S ⊆ {e,g} := fun h => hc.not_ge ((Finset.card_le_card h).trans Finset.card_le_two)
  obtain ⟨f,hf,hf'⟩ := Finset.not_subset.mp hh
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf'
  refine ⟨e,he,f,hf,g,hg,ordered (hs he) (hs hf) ?_,ordered (hs hf) (hs hg) ?_⟩
  · exact (hmin _ hf).lt_of_ne fun h => hf'.1 (first_inj T (hs hf) (hs he) h.symm)
  exact (hmax _ hf).lt_of_ne fun h => hf'.2 (first_inj T (hs hf) (hs hg) h)

end pencilLinks
end Orchard

#print axioms Orchard.pencilLinks.first_inj
#print axioms Orchard.pencilLinks.last_inj
#print axioms Orchard.pencilLinks.cardinal
#print axioms Orchard.pencilLinks.three_ordered
