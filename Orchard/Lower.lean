import Orchard.CycleCount
import Orchard.CyclicPoints
import Orchard.PairCount

/-!
# The cyclic orchard in the real affine plane

The trigonometric construction gives an injective family indexed by
`ZMod n`. Two distinct indices determine at most one further index. The
pair partition then counts actual lines, even when a completion is
one of the original two indices.
-/

open Finset
namespace Orchard

section Completion

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {κ : G} {f : G → Point}

/-- The line contains precisely the points indexed by the two given
    labels and their completion. Repetitions collapse in the finset. -/
theorem onLine_completion
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (Collinear (f i) (f j) (f k) ↔ i + j + k = κ))
    {i j : G} (hij : i ≠ j) :
    onLine f i j = {i, j, κ - (i + j)} := by
  ext k
  simp only [onLine, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  by_cases hi : i = k
  · subst k
    exact iff_of_true (left_mem_line _ _) (Or.inl rfl)
  by_cases hj : j = k
  · subst k
    exact iff_of_true (right_mem_line _ _) (Or.inr (Or.inl rfl))
  rw [h i j k hij hi hj, or_iff_right (Ne.symm hi), or_iff_right (Ne.symm hj),
    eq_sub_iff_add_eq, add_comm k]

theorem six_mul_triples_completion (hf : Function.Injective f)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (Collinear (f i) (f j) (f k) ↔ i + j + k = κ)) :
    6 * triples (univ.image f) = ((univ : Finset (G × G)).filter fun x =>
      x.1 ≠ x.2 ∧ κ - (x.1 + x.2) ≠ x.1 ∧ κ - (x.1 + x.2) ≠ x.2).card := by
  rw [six_mul_triples_index f hf]
  congr 1
  ext ⟨i, j⟩
  simp only [mem_filter, mem_offDiag, mem_univ, true_and]
  by_cases hij : i = j
  · simp [hij]
  · rw [onLine_completion h hij, card_triple_eq_three_iff]
    simp [hij, ne_comm]

end Completion

/-- An explicit incidence model, realized by a finite set
    of distinct real points, attains the formula at every positive size. -/
theorem cyclic_lower (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset Point, S.card = n ∧ triples S = formula n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨f, hf, h⟩ := cyclicPoints n
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, ZMod.card]
  · have hp : 6 * triples (univ.image f) = (cyclicPairs n).card := by
      simpa only [cyclicPairs, zero_sub] using six_mul_triples_completion hf h
    rw [card_cyclicPairs] at hp
    omega

theorem lower (n : ℕ) (hn : 0 < n) : Lower n := cyclic_lower n hn

theorem maximum_iff_upper (n : ℕ) (hn : 0 < n) : Maximum n ↔ Upper n := by
  rw [maximum_iff, and_iff_right (lower n hn)]

end Orchard

#print axioms Orchard.onLine_completion
#print axioms Orchard.six_mul_triples_completion
#print axioms Orchard.cyclic_lower
#print axioms Orchard.maximum_iff_upper
