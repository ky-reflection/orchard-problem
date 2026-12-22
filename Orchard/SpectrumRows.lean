import Orchard.SmallTranslation
import triples.orchard_spectrum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selecting bounded rows from the actual defect relation

Summing the degree tails up to a cutoff counts each ordered defect
at most once. The resulting pivot set has a small enough row loss
for the reflection argument. A separate estimate uses both orders of
the outlier rows, allowing for an overlap on distinct outlier pairs.
-/

namespace Orchard

open Finset

variable {G : Type*} [DecidableEq G] {A C : Finset G} {D : Finset (G × G)} {k : ℕ}

def labelDegree (D : Finset (G × G)) (x : G) : ℕ :=
  (D.filter fun a => a.1 = x).card

def lightLabels (A : Finset G) (D : Finset (G × G)) (t : ℕ) : Finset G :=
  A.filter fun x => labelDegree D x ≤ t

/-- Layer-cake identity for truncated degrees. -/
theorem labelDegree_tails (A : Finset G) (D : Finset (G × G)) (p : ℕ) :
    OrchardSpectrum.tails (fun t => ((A \ lightLabels A D t).card : ℤ)) p =
      ∑ x ∈ A, ((min p (labelDegree D x) : ℕ) : ℤ) := by
  induction p with
  | zero => simp [OrchardSpectrum.tails]
  | succ p ih =>
    have he : A \ lightLabels A D p = A.filter fun x => p < labelDegree D x := by
      ext x
      simp only [mem_sdiff, lightLabels, mem_filter, not_and, not_le]
      grind
    rw [OrchardSpectrum.tails, ih, he, ← sum_boole, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> omega

variable [AddCommGroup G] {κ : G}

theorem SmoothBudget.sum_labelDegree (h : SmoothBudget κ A k D) :
    ∑ x ∈ A, labelDegree D x = D.card := by
  have ht : (↑D : Set (G × G)).MapsTo Prod.fst ↑A :=
    fun _ ha => (mem_offDiag.mp (h.subset ha)).1
  exact (card_eq_sum_card_fiberwise ht).symm

theorem SmoothBudget.tails_le (h : SmoothBudget κ A k D) (p : ℕ) :
    OrchardSpectrum.tails (fun t => ((A \ lightLabels A D t).card : ℤ)) p ≤
      2 * ((A.card : ℤ) + k - 4) := by
  rw [labelDegree_tails]
  refine le_trans (b := ∑ x ∈ A, (labelDegree D x : ℤ)) ?_ ?_
  · apply sum_le_sum
    intro x _
    omega
  · rw [← Nat.cast_sum, h.sum_labelDegree]
    have := h.card
    omega

theorem SmoothBudget.missingRow_le_degree (h : SmoothBudget κ A k D) {x : G} (hx : x ∈ A) :
    (missingRow κ A x).card ≤ k + 1 + labelDegree D x := by
  have hr := h.row x hx
  have hh := card_filter_add_card_filter_not (s := missingRow κ A x) (fun y => (x, y) ∈ D)
  have hd : ((missingRow κ A x).filter fun y => (x,y) ∈ D).card ≤ labelDegree D x := by
    apply card_le_card_of_injOn (fun y => (x, y))
    · intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  omega

/-- The integer tail test now selects rows in a specified finite relation. -/
theorem SmoothBudget.choose_light (h : SmoothBudget κ A k D) {p : ℕ}
    (hp : 16*((A.card : ℤ)+k-4) < p*(2*(A.card-3*(k : ℤ))-3*((p : ℤ)+1)))
    (hd : 99*((k : ℤ)+p) ≤ 70*(A.card-2*(k : ℤ)-13)) :
    ∃ t < p, let X := lightLabels A D t
      X ⊆ A ∧ 3*(k+1+t+(A \ X).card) < X.card ∧
      99*((k : ℤ)+1+t) ≤ 70*(A.card-2*(k : ℤ)-13) ∧
      ∀ x ∈ X, (missingRow κ A x).card ≤ k+1+t := by
  obtain ⟨t, ht, h₁, h₂⟩ := OrchardSpectrum.choose_trim (h.tails_le p) hp hd
  have hx : lightLabels A D t ⊆ A := filter_subset _ _
  have hsize := card_sdiff_add_card_eq_card hx
  refine ⟨t, ht, hx, by omega, h₂, ?_⟩
  intro x hm
  exact (h.missingRow_le_degree (hx hm)).trans (Nat.add_le_add_left (mem_filter.mp hm).2 _)

/-- An outlier cannot complete a retained member back into the coset. -/
theorem CompletionClosed.outlier_row (hc : CompletionClosed κ C) {x : G}
    (hx : x ∉ C) (A : Finset G) :
    (A ∩ C).card ≤ (missingRow κ A x).card + (A \ C).card := by
  let R := fun y => κ - (x+y)
  have hs : A ∩ C ⊆ missingRow κ A x ∪ (A \ C).image R := by
    intro y hy
    obtain ⟨hy, hc'⟩ := mem_inter.mp hy
    by_cases hz : R y ∈ A
    · have hn : R y ∉ C := by
        intro h
        apply hx
        exact (hc.mem_completion_iff hc').mp (by rw [add_comm y x]; exact h)
      exact mem_union.mpr (.inr (mem_image.mpr
        ⟨R y, mem_sdiff.mpr ⟨hz, hn⟩, by unfold R; abel⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hy, hz⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- The general row quota, including its one diagonal allowance, suffices
to leave at most one smooth outlier. -/
theorem SmoothBudget.spectral_outlier_le_one (h : SmoothBudget κ A k D)
    (hc : CompletionClosed κ C) (hm : 3*k + 20 ≤ A.card)
    (ha : 3*k + 4*(A \ C).card < A.card) : (A \ C).card ≤ 1 := by
  have hu := card_sdiff_add_card_inter A C
  have hx (x : G) (hx : x ∈ A \ C) : A.card - 2*(A \ C).card ≤ (missingRow κ A x).card := by
    have := hc.outlier_row (mem_sdiff.mp hx).2 A
    omega
  have hq := (h.row_charges sdiff_subset hx).2
  let m := (A.card : ℤ)
  let a := ((A \ C).card : ℤ)
  rw [show ((A.card - 2*(A \ C).card : ℕ) : ℤ) = m-2*a by unfold m a; omega] at hq
  change 2*a*(m-2*a-k-1) - a*(a-1) ≤ (D.card : ℤ) at hq
  have hs : (D.card : ℤ) ≤ 2*(m+k-4) := by have := h.card; unfold m; omega
  by_contra! hn
  have hp := Int.mul_nonneg (show 0 ≤ a-2 by unfold a; omega)
    (show 0 ≤ 2*m-5*a-2*k-11 by unfold a m; omega)
  rw [show 2*a*(m-2*a-k-1) - a*(a-1) =
    (a-2)*(2*m-5*a-2*k-11) + 2*(2*m-2*k-11) by ring] at hq
  have hm' : 3*(k : ℤ)+20 ≤ m := by unfold m; omega
  omega

end Orchard

#print axioms Orchard.labelDegree_tails
#print axioms Orchard.SmoothBudget.choose_light
#print axioms Orchard.SmoothBudget.spectral_outlier_le_one
