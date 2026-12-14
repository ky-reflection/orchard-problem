import Orchard.DualEuler

/-!
# Chamber sides and their incidences

A test p is a side of a chamber if deleting its sign leaves a strict
cell on the wall p. Every such wall cell bounds exactly two chambers.
Their signs differ only at p.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def sides (S A : Finset Point) := S.filter fun p => A.erase p ∈ walls S p

variable {S A : Finset Point} {p : Point}

theorem sides_subset (S A : Finset Point) : sides S A ⊆ S := filter_subset _ _

theorem mem_sides (ha : A ⊆ S) (hp : p ∈ S) :
    p ∈ sides S A ↔ ∃ x, val p x = 0 ∧ Strict (S.erase p) A x := by
  have he : ∀ q ∈ S.erase p, q ∈ A.erase p ↔ q ∈ A := by
    intro q hq
    rw [mem_erase, and_iff_right (mem_erase.mp hq).1]
  rw [sides, mem_filter, and_iff_right hp, walls, mem_cells, and_iff_right (erase_subset_erase _ ha)]
  simp only [on_singleton]
  constructor
  · rintro ⟨x,hx,hs⟩
    exact ⟨x,hx,hs.congr he⟩
  · rintro ⟨x,hx,hs⟩
    exact ⟨x,hx,hs.congr fun q hq => (he q hq).symm⟩

theorem wall_chambers (hp : p ∈ S) (hw : A ∈ walls S p) :
    A ∈ chambers S ∧ insert p A ∈ chambers S ∧ p ∉ A := by
  have he : chambers S = negative (S.erase p) ∅ p ∪
      (positive (S.erase p) ∅ p).image (insert p) := by
    rw [← cut_insert (notMem_erase _ _), insert_erase hp, chambers]
  have ht : A ∈ negative (S.erase p) ∅ p ∩ positive (S.erase p) ∅ p := by
    rw [cut_both (transverse_empty p)]
    exact hw
  rw [he]
  obtain ⟨hn,hp'⟩ := mem_inter.mp ht
  exact ⟨mem_union_left _ hn, mem_union_right _ (mem_image_of_mem _ hp'),
    fun h => notMem_erase _ _ ((mem_negative.mp hn).1 h)⟩

theorem adjacent (h : p ∈ sides S A) :
    A.erase p ∈ chambers S ∧ insert p A ∈ chambers S := by
  obtain ⟨hp, hw⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂,_⟩ := wall_chambers hp hw
  rw [insert_erase_eq_insert] at h₂
  exact ⟨h₁,h₂⟩

theorem incident_chambers (hp : p ∈ S) :
    (chambers S).filter (fun A => p ∈ sides S A) =
      walls S p ∪ (walls S p).image (insert p) := by
  ext A
  rw [mem_filter, mem_union]
  constructor
  · rintro ⟨_,hm⟩
    have hw := (mem_filter.mp hm).2
    by_cases ha : p ∈ A
    · exact Or.inr (mem_image.mpr ⟨_, hw, insert_erase ha⟩)
    · exact Or.inl (by rwa [erase_eq_of_notMem ha] at hw)
  · rintro (h|h)
    · obtain ⟨ha,_,hn⟩ := wall_chambers hp h
      exact ⟨ha, mem_filter.mpr ⟨hp, by rwa [erase_eq_of_notMem hn]⟩⟩
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      obtain ⟨_,ha,hn⟩ := wall_chambers hp hb
      exact ⟨ha, mem_filter.mpr ⟨hp, by rwa [erase_insert hn]⟩⟩

theorem count_incident_chambers (hp : p ∈ S) :
    ((chambers S).filter fun A => p ∈ sides S A).card = 2 * (walls S p).card := by
  have hd : Disjoint (walls S p) ((walls S p).image (insert p)) := by
    apply disjoint_left.mpr
    intro A h h'
    obtain ⟨B,_,rfl⟩ := mem_image.mp h'
    exact (wall_chambers hp h).2.2 (mem_insert_self _ _)
  have hi : Set.InjOn (insert p) (↑(walls S p) : Set (Finset Point)) := by
    intro A ha B hb he
    simpa only [erase_insert (wall_chambers hp ha).2.2, erase_insert (wall_chambers hp hb).2.2]
      using congrArg (fun T : Finset Point => T.erase p) he
  rw [incident_chambers hp, card_union_of_disjoint hd, card_image_of_injOn hi, two_mul]

theorem sides_sum (hn : 2 ≤ S.card) :
    ∑ A ∈ chambers S, (sides S A).card = 4 * edges S := by
  calc
    _ = ∑ p ∈ S, ((chambers S).filter fun A => p ∈ sides S A).card := by
      simp only [card_eq_sum_ones, sum_filter, sides, mem_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      simp only [hp, true_and]
    _ = ∑ p ∈ S, 2 * (walls S p).card :=
      sum_congr rfl fun _ hp => count_incident_chambers hp
    _ = _ := by rw [← mul_sum, walls_sum hn, ← Nat.mul_assoc]

end Orchard.Dual

#print axioms Orchard.Dual.mem_sides
#print axioms Orchard.Dual.wall_chambers
#print axioms Orchard.Dual.sides_sum
