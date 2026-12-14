import Orchard.WiringSeparation

/-!
# Three doubled directions

Suppose X, Y and X+Y are all doubled coordinates on the same set
of 2m points. Sweeping between the three pairs of consecutive
directions costs at least ⌈m/2⌉ ordinary lines in each open sector.
Lines with a repeated direction are excluded from all three sectors.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {S T : Finset Point} {X Y U V : Point → ℝ} {a b : Point} {m : ℕ}

theorem ExactChart.add_right (h : ExactChart T T X Y) : ExactChart T T X (X+Y) := by
  refine ⟨⟨h.subset,h.small,?_,?_,?_⟩,?_⟩
  · intro a ha b hb hx hy
    simp only [Pi.add_apply,hx,add_right_inj] at hy
    exact h.distinct _ ha _ hb hx hy
  · intro a ha b hb c hc e
    simp only [Pi.add_apply]
    linear_combination h.collinear _ ha _ hb _ hc e
  · exact fun _ _ _ _ _ _ _ he => (mem_pointsOn.mp he).1
  intro a ha b hb c hc e
  apply h.reflects _ ha _ hb _ hc
  simp only [Pi.add_apply] at e
  linear_combination e

theorem ExactChart.add_left (h : ExactChart T T X Y) : ExactChart T T (X+Y) Y := by
  refine ⟨⟨h.subset,h.small,?_,?_,?_⟩,?_⟩
  · intro a ha b hb hx hy
    simp only [Pi.add_apply,hy,add_left_inj] at hx
    exact h.distinct _ ha _ hb hx hy
  · intro a ha b hb c hc e
    simp only [Pi.add_apply]
    linear_combination h.collinear _ ha _ hb _ hc e
  · exact fun _ _ _ _ _ _ _ he => (mem_pointsOn.mp he).1
  intro a ha b hb c hc e
  apply h.reflects _ ha _ hb _ hc
  simp only [Pi.add_apply] at e
  linear_combination e

theorem ExactChart.minimum (h : ExactChart T T X Y)
    (ht : T.card = 2*m) (hm : 0 < m) (hx : Twice T X) (hy : Twice T Y) :
    (m+1)/2 ≤ (crossings T T X Y 2).card := by
  have := h.balance ht hm h.distinct hx hy
  omega

theorem split_sign (X Y : Point → ℝ) (a b : Point) :
    (Inv (-X) Y a b → ¬ Inv X (X+Y) a b ∧ ¬ Inv (X+Y) Y a b) ∧
    (Inv X (X+Y) a b → ¬ Inv (X+Y) Y a b) ∧
    ((Inv (-X) Y a b ∨ Inv X (X+Y) a b ∨ Inv (X+Y) Y a b) →
      X a ≠ X b ∧ Y a ≠ Y b ∧ (X+Y) a ≠ (X+Y) b) := by
  simp only [Inv,mul_neg_iff,sub_neg,sub_pos,Pi.neg_apply,Pi.add_apply,neg_lt_neg_iff]
  grind

theorem disjoint_sectors (h : ExactChart T T X Y)
    (he : ∀ a b, Inv X Y a b → ¬ Inv U V a b) :
    Disjoint (crossings T T X Y 2) (crossings T T U V 2) := by
  apply disjoint_left.mpr
  intro l hl hr
  obtain ⟨_,a,ha,b,hb,hi,rfl⟩ := mem_filter.mp hl
  obtain ⟨_,c,hc,d,hd,hj,heq⟩ := mem_filter.mp hr
  have hc' : c ∈ pointsOn T (line a b) := mem_pointsOn.mpr ⟨hc,heq ▸ left_mem_line _ _⟩
  have hd' : d ∈ pointsOn T (line a b) := mem_pointsOn.mpr ⟨hd,heq ▸ right_mem_line _ _⟩
  exact he _ _ (h.all_inv ha hb hi hc' hd' hj.ne) hj

theorem sectors_card_le (h : ExactChart T T X Y)
    (hs : T ⊆ S)
    (hw : ∀ a ∈ T, ∀ b ∈ T, X a ≠ X b → Y a ≠ Y b → (X+Y) a ≠ (X+Y) b →
      pointsOn S (line a b) ⊆ T) :
    (crossings T T (-X) Y 2).card + (crossings T T X (X+Y) 2).card +
      (crossings T T (X+Y) Y 2).card ≤ (ordinaryLines S).card := by
  let A := crossings T T (-X) Y 2
  let B := crossings T T X (X+Y) 2
  let C := crossings T T (X+Y) Y 2
  have hab : Disjoint A B :=
    disjoint_sectors h.opposite fun a b he => ((split_sign X Y a b).1 he).1
  have hac : Disjoint A C :=
    disjoint_sectors h.opposite fun a b he => ((split_sign X Y a b).1 he).2
  have hbc : Disjoint B C := disjoint_sectors h.add_right fun a b => (split_sign X Y a b).2.1
  have hd : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hac,hbc⟩
  have hsub : A ∪ B ∪ C ⊆ ordinaryLines S := by
    intro l hl
    have hu : l ∈ ordinaryLines T ∧ ∃ a ∈ T, ∃ b ∈ T, line a b = l ∧
        (Inv (-X) Y a b ∨ Inv X (X+Y) a b ∨ Inv (X+Y) Y a b) := by
      rcases mem_union.mp hl with h|h
      · rcases mem_union.mp h with h|h
        · obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
          exact ⟨hu,a,ha,b,hb,hf,.inl he⟩
        obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
        exact ⟨hu,a,ha,b,hb,hf,.inr (.inl he)⟩
      obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
      exact ⟨hu,a,ha,b,hb,hf,.inr (.inr he)⟩
    obtain ⟨hu,a,ha,b,hb,rfl,he⟩ := hu
    obtain ⟨h₁,h₂,h₃⟩ := (split_sign X Y a b).2.2 he
    have hf := hw _ ha _ hb h₁ h₂ h₃
    have heq : pointsOn S (line a b) = pointsOn T (line a b) := by
      ext c
      exact ⟨fun h => mem_pointsOn.mpr ⟨hf h,(mem_pointsOn.mp h).2⟩,
        fun h => mem_pointsOn.mpr ⟨hs (mem_pointsOn.mp h).1,(mem_pointsOn.mp h).2⟩⟩
    rw [mem_ordinaryLines,heq]
    exact mem_ordinaryLines.mp hu
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd,card_union_of_disjoint hab] at hc
  exact hc

theorem three_sectors (h : ExactChart T T X Y) (ht : T.card = 2*m) (hm : 0 < m)
    (hx : Twice T X) (hy : Twice T Y) (hz : Twice T (X+Y))
    (hs : T ⊆ S)
    (hw : ∀ a ∈ T, ∀ b ∈ T, X a ≠ X b → Y a ≠ Y b → (X+Y) a ≠ (X+Y) b →
      pointsOn S (line a b) ⊆ T) :
    3*((m+1)/2) ≤ (ordinaryLines S).card := by
  have hc := sectors_card_le h hs hw
  have hu := h.opposite.minimum ht hm hx.neg hy
  have hv := h.add_right.minimum ht hm hx hz
  have hw := h.add_left.minimum ht hm hz hy
  omega

end Orchard.Wiring

#print axioms Orchard.Wiring.three_sectors
