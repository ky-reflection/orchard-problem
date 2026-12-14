import Orchard.Dual

/-!
# Inserting a test plane

A sign cell splits exactly when it meets the new plane. A transverse
plane through the origin contributes one additional sign vector for
each such cell. This counts actual realizable signs, including in
restrictions of the arrangement where several cuts coincide.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S Z A : Finset Point} {p : Point}

def negative (S Z : Finset Point) (p : Point) :=
  S.powerset.filter fun A => ∃ x, On Z x ∧ Strict S A x ∧ val p x < 0

def positive (S Z : Finset Point) (p : Point) :=
  S.powerset.filter fun A => ∃ x, On Z x ∧ Strict S A x ∧ 0 < val p x

theorem mem_negative :
    A ∈ negative S Z p ↔ A ⊆ S ∧ ∃ x, On Z x ∧ Strict S A x ∧ val p x < 0 := by
  simp only [negative, mem_filter, mem_powerset]

theorem mem_positive :
    A ∈ positive S Z p ↔ A ⊆ S ∧ ∃ x, On Z x ∧ Strict S A x ∧ 0 < val p x := by
  simp only [positive, mem_filter, mem_powerset]

theorem cut_both (ht : transverse p Z) :
    negative S Z p ∩ positive S Z p = cells S (insert p Z) := by
  ext A
  rw [mem_inter, mem_negative, mem_positive, mem_cells]
  constructor
  · rintro ⟨⟨hs,x,hx,h₁,hp⟩, _,y,hy,h₂,hq⟩
    refine ⟨hs, mix x y (val p y) (-val p x), (hx.mix hy _ _).insert ?_,
      h₁.positive_mix h₂ hq (neg_pos.mpr hp)⟩
    rw [val_mix]
    ring1
  · rintro ⟨hs,x,hx,h₁⟩
    obtain ⟨y,hy,hq⟩ := ht.positive
    have hp := hx p (mem_insert_self _ _)
    have hz := hx.mono (subset_insert p Z)
    obtain ⟨t,h₂⟩ := h₁.move y
    obtain ⟨s,h₃⟩ := h₁.move (mix y y 0 (-1))
    refine ⟨⟨hs,_,hz.mix (hy.mix hy 0 (-1)) s 1,h₃,?_⟩, ⟨hs,_,hz.mix hy t 1,h₂,?_⟩⟩
    · simpa [val_mix, hp] using hq
    · simpa [val_mix, hp] using hq

theorem cut_either (ht : transverse p Z) :
    negative S Z p ∪ positive S Z p = cells S Z := by
  ext A
  rw [mem_union, mem_cells]
  constructor
  · rintro (h | h)
    · obtain ⟨ha,x,hx,h,_⟩ := mem_negative.mp h
      exact ⟨ha,x,hx,h⟩
    · obtain ⟨ha,x,hx,h,_⟩ := mem_positive.mp h
      exact ⟨ha,x,hx,h⟩
  · rintro ⟨ha,x,hx,h⟩
    rcases lt_trichotomy (val p x) 0 with h₁ | h₁ | h₁
    · exact Or.inl (mem_negative.mpr ⟨ha,x,hx,h,h₁⟩)
    · have hh : A ∈ cells S (insert p Z) := mem_cells.mpr ⟨ha,x,hx.insert h₁,h⟩
      rw [← cut_both ht] at hh
      exact Or.inl (mem_inter.mp hh).1
    · exact Or.inr (mem_positive.mpr ⟨ha,x,hx,h,h₁⟩)

theorem cut_insert (hp : p ∉ S) (Z : Finset Point) :
    cells (insert p S) Z = negative S Z p ∪ (positive S Z p).image (insert p) := by
  ext A
  rw [mem_union, mem_cells]
  constructor
  · rintro ⟨ha,x,hx,h⟩
    have h₁ := h p (mem_insert_self _ _)
    have hs := h.mono (subset_insert p S)
    by_cases h₂ : p ∈ A
    · right
      have hsub : A.erase p ⊆ S := by
        intro q hq
        obtain ⟨hne,hm⟩ := mem_erase.mp hq
        exact (mem_insert.mp (ha hm)).resolve_left hne
      refine mem_image.mpr ⟨A.erase p,mem_positive.mpr
        ⟨hsub,x,hx,hs.congr ?_,by simpa [signed,h₂] using h₁⟩, insert_erase h₂⟩
      intro q hq
      simp [show q ≠ p from fun he => hp (he ▸ hq)]
    · left
      have hsub : A ⊆ S := by
        intro q hq
        exact (mem_insert.mp (ha hq)).resolve_left (fun he => h₂ (he ▸ hq))
      exact mem_negative.mpr ⟨hsub,x,hx,hs,by simpa [signed,h₂] using h₁⟩
  · rintro (hn | hp')
    · obtain ⟨ha,x,hx,h,h₁⟩ := mem_negative.mp hn
      refine ⟨ha.trans (subset_insert _ _),x,hx,?_⟩
      intro q hq
      rcases mem_insert.mp hq with he | hq
      · subst q
        simpa [signed,show p ∉ A from fun hm => hp (ha hm)] using h₁
      · exact h q hq
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp hp'
      obtain ⟨ha,x,hx,h,h₁⟩ := mem_positive.mp hb
      refine ⟨insert_subset_insert _ ha,x,hx,?_⟩
      intro q hq
      rcases mem_insert.mp hq with he | hq
      · subst q
        simpa [signed] using h₁
      · have hn : q ≠ p := fun he => hp (he ▸ hq)
        simpa only [signed, mem_insert, hn, false_or] using h q hq

theorem insert_disjoint (hp : p ∉ S) (Z : Finset Point) :
    Disjoint (negative S Z p) ((positive S Z p).image (insert p)) := by
  apply disjoint_left.mpr
  intro A ha hb
  obtain ⟨B,_,rfl⟩ := mem_image.mp hb
  exact hp ((mem_negative.mp ha).1 (mem_insert_self _ _))

theorem insert_inj (hp : p ∉ S) (Z : Finset Point) :
    Set.InjOn (insert p) (↑(positive S Z p) : Set (Finset Point)) := by
  intro A ha B hb he
  have ha' : p ∉ A := fun h => hp ((mem_positive.mp ha).1 h)
  have hb' : p ∉ B := fun h => hp ((mem_positive.mp hb).1 h)
  simpa only [erase_insert ha',erase_insert hb'] using congrArg (fun U : Finset Point => U.erase p) he

theorem cells_insert (hp : p ∉ S) (ht : transverse p Z) :
    (cells (insert p S) Z).card = (cells S Z).card + (cells S (insert p Z)).card := by
  rw [cut_insert hp, card_union_of_disjoint (insert_disjoint hp Z),
    card_image_of_injOn (insert_inj hp Z), ← cut_either ht, ← cut_both ht,
    card_union_add_card_inter]

theorem cells_empty (Z : Finset Point) : cells ∅ Z = {∅} := by
  ext A
  rw [mem_cells, mem_singleton]
  constructor
  · exact fun h => subset_empty.mp h.1
  · rintro rfl
    exact ⟨Subset.rfl,⟨0,0,0⟩,by simp [On,val],by simp [Strict]⟩

theorem chambers_insert (hp : p ∉ S) :
    (chambers (insert p S)).card = (chambers S).card + (cells S {p}).card :=
  cells_insert hp (transverse_empty p)

end Orchard.Dual

#print axioms Orchard.Dual.cut_both
#print axioms Orchard.Dual.cells_insert
#print axioms Orchard.Dual.chambers_insert
