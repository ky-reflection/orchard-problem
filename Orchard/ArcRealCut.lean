import Orchard.ArcRealBudget

/-!
# The two sides of an exact-triple cut

A triple is internal to one side or has two points on one side
and one on the other. The resulting identity on cross pairs bounds
the number of exact triples through the exterior without reference
to the missing labels.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration

variable {S W : Finset Point}

theorem triples_four_classes (hs : W ⊆ S) :
    triples S = (inner S W).card + (inner S (S \ W)).card +
      (twos S W).card + (twos S (S \ W)).card := by
  have ho : S \ W ⊆ S := sdiff_subset
  rw [triples, card_on (Subset.refl (tripleLines S)),
    card_on (show inner S W ⊆ tripleLines S from filter_subset _ _),
    card_on (show inner S (S \ W) ⊆ tripleLines S from filter_subset _ _),
    card_on (show twos S W ⊆ tripleLines S from filter_subset _ _),
    card_on (show twos S (S \ W) ⊆ tripleLines S from filter_subset _ _),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have hh := on_sizes W (S \ W) l
  rw [union_sdiff_of_subset hs, inter_sdiff_self, (mem_tripleLines.mp hl).2] at hh
  simp only [pointsOn, filter_empty, card_empty] at hh
  simp only [inner, twos, mem_filter, hl, true_and, inter_eq_right.mpr hs, inter_eq_right.mpr ho]
  unfold pointsOn
  split_ifs <;> omega

theorem cross_pairs_exact (hs : W ⊆ S) :
    W.card * (S \ W).card =
      2 * (twos S W).card + 2 * (twos S (S \ W)).card + cut S W := by
  have ho : S \ W ⊆ S := sdiff_subset
  have h₁ := internal_pairs S W
  have h₂ := internal_pairs S (S \ W)
  rw [inter_eq_right.mpr hs, card_defectBlock_self] at h₁
  rw [inter_eq_right.mpr ho, card_defectBlock_self] at h₂
  have h₃ : 6*triples S + 2*defects S = pairs S.card := pair_equation S
  have he : S.card = W.card + (S \ W).card :=
    ((Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card hs)).symm
  rw [he, pairs_add, Nat.mul_assoc] at h₃
  have := triples_four_classes hs
  have := defects_cut hs
  omega

theorem cross_pairs_upper (hs : W ⊆ S) :
    W.card * (S \ W).card ≤ 2 * (twos S W).card + pairs (S \ W).card + cut S W := by
  have ho : S \ W ⊆ S := sdiff_subset
  have h₂ := internal_pairs S (S \ W)
  rw [inter_eq_right.mpr ho] at h₂
  rw [cross_pairs_exact hs]
  omega

theorem cast_pairs (m : ℕ) : (pairs m : ℤ) = (m:ℤ)*((m:ℤ)-1) := by
  rw [pairs, Nat.mul_sub_one, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, mul_sub_one]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {g : Point → G}

theorem GroupModel.core_failures (h : GroupModel W κ g) (hs : W ⊆ S) :
    (missingPairs κ (W.image g)).card ≤ W.card + 2 * (twos S W).card +
      (defectBlock S W W).card := by
  let A := W.image g
  let D := labelledDefects S W g
  have ht : missingPairs κ A ⊆ A.diag ∪ offFailures κ A D ∪ D := by
    intro a ha
    by_cases hd : a ∈ D
    · exact mem_union.mpr (.inr hd)
    by_cases he : a.1 = a.2
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_diag.mpr
        ⟨(mem_missingPairs.mp ha).1, he⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨ha,he,hd⟩))))
  have hd : D.card ≤ (defectBlock S W W).card := card_image_le
  have hu := (card_le_card ht).trans (card_union_le _ _)
  apply hu.trans
  apply Nat.add_le_add _ hd
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (h.offFailures_twos hs))
  exact le_of_eq ((diag_card A).trans h.card_labels)

end Orchard

#print axioms Orchard.triples_four_classes
#print axioms Orchard.cross_pairs_exact
#print axioms Orchard.cross_pairs_upper
#print axioms Orchard.GroupModel.core_failures
