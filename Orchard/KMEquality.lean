import Orchard.KellyMoser

/-!
# Equality constraints when the ordinary lines form a perfect matching

At degree one the pointwise lower bound gives two exposed ordinary
lines. There are exactly half as many ordinary lines as originals, so
the four-point upper bound in every column must also be attained.
The binary choices at the two endpoints of each ordinary line then
produce all four corners of the corresponding projective grid.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

variable {S : Finset Point} {l : Set Point} {p a b : Point}

/-- Each original has exactly one ordinary line. -/
def Perfect (S : Finset Point) : Prop := ∀ p ∈ S, (incidentLines S p 2).card = 1

theorem Perfect.count (h : Perfect S) : 2 * (ordinaryLines S).card = S.card := by
  have hc : ∑ p ∈ S, (incidentLines S p 2).card = S.card * 1 :=
    sum_const_nat fun _ hp => h _ hp
  rwa [sum_ordinary_incidence, mul_one] at hc

theorem Perfect.sum_eq (h : Perfect S) (hn : 3 ≤ S.card) :
    ∑ p ∈ S, (neighbours S p).card = 2 * S.card := by
  have hc : ∑ _ ∈ S, 2 ≤ ∑ p ∈ S, (neighbours S p).card :=
    sum_le_sum fun _ hp => one_rank hp (h _ hp) hn
  rw [sum_const, smul_eq_mul] at hc
  have := h.count
  have := sum_column_le S
  omega

theorem Perfect.row_eq (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) :
    (neighbours S p).card = 2 := by
  have he := one_rank hp (h _ hp) hn
  have hb : ∑ _ ∈ S.erase p, 2 ≤ ∑ q ∈ S.erase p, (neighbours S q).card := by
    apply sum_le_sum
    intro q hq
    have hqs := (mem_erase.mp hq).2
    exact one_rank hqs (h _ hqs) hn
  have ha := sum_erase_add _ (fun q => (neighbours S q).card) hp
  rw [h.sum_eq hn] at ha
  rw [sum_const, smul_eq_mul] at hb
  have := card_erase_add_one hp
  omega

theorem Perfect.column_eq (h : Perfect S) (hn : 3 ≤ S.card) (hl : l ∈ ordinaryLines S) :
    (exposedAt S l).card = 4 := by
  have hc : (exposedAt S l).card ≤ 4 := column_bound hl
  have hb : ∑ k ∈ (ordinaryLines S).erase l, (exposedAt S k).card ≤
      ∑ _ ∈ (ordinaryLines S).erase l, 4 :=
    sum_le_sum fun _ hk => column_bound (mem_erase.mp hk).2
  have ha := sum_erase_add _ (fun k => (exposedAt S k).card) hl
  rw [← sum_neighbours, h.sum_eq hn] at ha
  rw [sum_const, smul_eq_mul] at hb
  have := card_erase_add_one hl
  have := h.count
  omega

def corner (S : Finset Point) (l : Set Point) (a b p : Point) : Bool × Bool :=
  (slot S l a p, slot S l b p)

theorem on_pencil_of_equal_slot (ha : a ∈ pointsOn S l) (hb : b ∈ pointsOn S l)
    (hab : a ≠ b) {q : Point} (hp : p ∈ exposedAt S l) (hq : q ∈ exposedAt S l)
    (he : slot S l a p = slot S l a q) : q ∈ line a p := by
  obtain ⟨ha, ha'⟩ := mem_pointsOn.mp ha
  obtain ⟨_, hb'⟩ := mem_pointsOn.mp hb
  obtain ⟨hp, hl₁⟩ := mem_filter.mp hp
  obtain ⟨hq, hl₂⟩ := mem_filter.mp hq
  have h₁ := slot_equal ha hab ha' hb' hp hq hl₁ hl₂ he
  rw [← area_eq_zero, area_swap, area_cycle a q p, area_cycle q p a, h₁, neg_zero]

theorem corner_inj (ha : a ∈ pointsOn S l) (hb : b ∈ pointsOn S l) (hab : a ≠ b) :
    Set.InjOn (corner S l a b) ↑(exposedAt S l) := by
  intro p hp q hq he
  have h₁ := on_pencil_of_equal_slot ha hb hab hp hq (congrArg Prod.fst he)
  have h₂ := on_pencil_of_equal_slot hb ha hab.symm hp hq (congrArg Prod.snd he)
  rw [← area_eq_zero, area_cycle, area_eq_zero] at h₁ h₂
  by_contra hpq
  have hl := (mem_filter.mp hp).2
  have hi := (mem_ordinaryLines.mp (mem_filter.mp hl).1).1
  have heq := line_unique hi (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 hab
  have hx := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩ h₁ h₂ hab
  have he' := heq.trans hx.symm
  exact neighbour_avoids hl (he'.symm ▸ left_mem_line p q)

theorem Perfect.four_corners (h : Perfect S) (hn : 3 ≤ S.card) (hl : l ∈ ordinaryLines S)
    (ha : a ∈ pointsOn S l) (hb : b ∈ pointsOn S l) (hab : a ≠ b) :
    (exposedAt S l).image (corner S l a b) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_image_of_injOn (corner_inj ha hb hab), h.column_eq hn hl]
  decide

/-- The four corners form a full component when no fourth point
can lie on a row or column. Both rulings are recorded explicitly. -/
theorem Perfect.rectangle (h : Perfect S) (hn : 3 ≤ S.card) (hl : l ∈ ordinaryLines S)
    (ha : a ∈ pointsOn S l) (hb : b ∈ pointsOn S l) (hab : a ≠ b) :
    ∃ f : Bool × Bool → Point, Function.Injective f ∧
      (∀ i, f i ∈ exposedAt S l) ∧
      (∀ i j, i.1 = j.1 → f j ∈ line a (f i)) ∧
      (∀ i j, i.2 = j.2 → f j ∈ line b (f i)) := by
  have hf (i : Bool × Bool) : ∃ p ∈ exposedAt S l, corner S l a b p = i := by
    apply mem_image.mp
    rw [h.four_corners hn hl ha hb hab]
    exact mem_univ _
  choose f hmem he using hf
  refine ⟨f, fun i j heq => ?_, hmem, ?_, ?_⟩
  · rw [← he i, ← he j, heq]
  · intro i j hij
    apply on_pencil_of_equal_slot ha hb hab (hmem i) (hmem j)
    exact (congrArg Prod.fst (he i)).trans (hij.trans (congrArg Prod.fst (he j)).symm)
  · intro i j hij
    apply on_pencil_of_equal_slot hb ha hab.symm (hmem i) (hmem j)
    exact (congrArg Prod.snd (he i)).trans (hij.trans (congrArg Prod.snd (he j)).symm)

end Orchard.KM

#print axioms Orchard.KM.Perfect.row_eq
#print axioms Orchard.KM.Perfect.column_eq
#print axioms Orchard.KM.Perfect.four_corners
#print axioms Orchard.KM.Perfect.rectangle
