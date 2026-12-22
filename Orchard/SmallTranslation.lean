import Orchard.SmallDefect

/-!
# Translation and outlier estimates with an external complement

A successful arrow pair outside the defect relation must use one
uncharged place in a source row or a translated row. For outliers,
count both the expensive rows and their transposes. Only distinct
outlier pairs can occur in the intersection.
-/

namespace Orchard.SmoothBudget

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A X : Finset G} {k : ℕ} {D : Finset (G × G)}

/-- The second rectangle estimate, with the actual number of defects. -/
theorem translation_defect_le (h : SmoothBudget κ A k D) (g : G) :
    ((A.card : ℤ) - (lostBy A g).card) * ((lostBy A g).card - 2 * (k : ℤ) - 2) ≤ D.card := by
  let B := A.filter fun x => x + g ∈ A
  let C := B.image fun x => x + g
  let R := unchargedRows κ A D B
  let T := unchargedRows κ A D C
  let f : G × G → G × G := fun a =>
    if κ - (a.1 + g + a.2) ∈ A then (a.1, κ - (a.1 + g + a.2)) else (a.2, a.1 + g)
  let r : G × G → G × G := fun b =>
    if b.1 + g ∈ A then (b.1, κ - (b.1 + g + b.2)) else (b.2 - g, b.1)
  have hi (a : G × G) (ha : a ∈ B ×ˢ lostBy A g) : r (f a) = a := by
    obtain ⟨hx, hy⟩ := mem_product.mp ha
    have hb := (mem_filter.mp hx).2
    have hl := (mem_lostBy.mp hy).2
    by_cases he : κ - (a.1 + g + a.2) ∈ A
    · simp only [f, r, ite_eq_left he, ite_eq_left hb]
      exact Prod.ext rfl (by dsimp; abel)
    · simp [f, r, he, hl]
  have hh : (B ×ˢ lostBy A g).card ≤ (D ∪ R ∪ T.image Prod.swap).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hx, hy⟩ := mem_product.mp ha
      obtain ⟨hm, hb⟩ := mem_filter.mp hx
      obtain ⟨hn, hl⟩ := mem_lostBy.mp hy
      by_cases hd : f a ∈ D
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
      by_cases he : κ - (a.1 + g + a.2) ∈ A
      · refine mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨?_, ?_, hd⟩))))
        · unfold f
          rw [ite_eq_left he]
          refine mem_missingPairs.mpr ⟨hm, he, ?_⟩
          change κ - (a.1 + (κ - (a.1 + g + a.2))) ∉ A
          rwa [show κ - (a.1 + (κ - (a.1 + g + a.2))) = a.2 + g by abel]
        · simpa only [f, ite_eq_left he] using hx
      · have hf : f a = (a.2, a.1 + g) := by simp [f, he]
        rw [hf] at hd
        refine mem_union.mpr (.inr (mem_image.mpr ⟨(a.1 + g, a.2), ?_, hf.symm⟩))
        exact mem_filter.mpr ⟨mem_missingPairs.mpr ⟨hb, hn, he⟩,
          mem_image_of_mem _ hx, fun hm => hd (h.symm _ _ hm)⟩
    · intro a ha b hb he
      rw [← hi a ha, ← hi b hb, he]
  have hC : C ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hr : R.card ≤ (k + 1) * B.card := h.uncharged_le (filter_subset _ _)
  have ht : (T.image Prod.swap).card ≤ (k + 1) * B.card :=
    card_image_le.trans ((h.uncharged_le hC).trans (Nat.mul_le_mul_left _ card_image_le))
  have hc : B.card + (lostBy A g).card = A.card := card_filter_add_card_filter_not _
  have h₁ := card_union_le (D ∪ R) (T.image Prod.swap)
  have h₂ := card_union_le D R
  rw [card_product] at hh
  rw [show (A.card : ℤ) - (lostBy A g).card = B.card by omega]
  rw [show (B.card : ℤ) * ((lostBy A g).card - 2 * (k : ℤ) - 2) =
    ↑(B.card * (lostBy A g).card) - 2 * (↑((k + 1) * B.card) : ℤ) by push_cast; ring]
  omega

theorem exists_row (h : SmoothBudget κ A k D) (hk : 2 * k ≤ A.card + 7) :
    ∃ x ∈ A, (missingRow κ A x).card ≤ k + 3 := by
  by_contra! hn
  have hr := card_missingPairs_ge_rows (κ := κ) (s := A) (Subset.refl A) (n := k + 4)
    (fun x hx => hn x hx)
  have hd := h.missingPairs_le
  rw [Nat.mul_add] at hr
  rw [mul_add] at hd
  omega

/-- Charge a set of rows once and then in both coordinate orders. -/
theorem row_charges (h : SmoothBudget κ A k D) (hX : X ⊆ A) {n : ℕ}
    (hn : ∀ x ∈ X, n ≤ (missingRow κ A x).card) :
    (X.card : ℤ) * ((n : ℤ) - k - 1) ≤ D.card ∧
      2 * X.card * ((n : ℤ) - k - 1) - X.card * ((X.card : ℤ) - 1) ≤ D.card := by
  let R := D.filter fun a => a.1 ∈ X
  let T := R.image Prod.swap
  let U := unchargedRows κ A D X
  have hm : n * X.card ≤ (missingRectangle κ A X A).card := by
    apply mul_card_image_le_card_of_maps_to (f := Prod.fst)
      (fun _ ha => (mem_missingRectangle.mp ha).1)
    intro x hx
    refine (hn _ hx).trans (card_le_card_of_injOn (fun y => (x, y)) ?_ ?_)
    · intro y hy
      exact mem_filter.mpr ⟨mem_missingRectangle.mpr ⟨hx, mem_filter.mp hy⟩, rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hs : missingRectangle κ A X A ⊆ R ∪ U := by
    intro a ha
    obtain ⟨hx, hy, hz⟩ := mem_missingRectangle.mp ha
    by_cases hd : a ∈ D
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hd, hx⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_missingPairs.mpr ⟨hX hx, hy, hz⟩, hx, hd⟩))
  have hu : U.card ≤ (k + 1) * X.card := h.uncharged_le hX
  have hr : (X.card : ℤ) * ((n : ℤ) - k - 1) ≤ R.card := by
    have ht := hm.trans ((card_le_card hs).trans (card_union_le _ _))
    rw [show (X.card : ℤ) * ((n : ℤ) - k - 1) =
      ↑(n * X.card) - (↑((k + 1) * X.card) : ℤ) by push_cast; ring]
    omega
  have hr' : R ⊆ D := filter_subset _ _
  have ht : T ⊆ D := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact h.symm _ _ (hr' hb)
  have hi : R ∩ T ⊆ X.offDiag := by
    intro a ha
    obtain ⟨hr, ht⟩ := mem_inter.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
    exact mem_offDiag.mpr ⟨(mem_filter.mp hr).2, (mem_filter.mp hb).2,
      (mem_offDiag.mp (h.subset (hr' hr))).2.2⟩
  have hc : T.card = R.card := card_image_of_injective _ Prod.swap_injective
  have h₁ := card_union_add_card_inter R T
  have h₂ := card_le_card (union_subset hr' ht)
  have h₃ := card_le_card hi
  rw [offDiag_card] at h₃
  have h₄ := Nat.le_mul_self X.card
  refine ⟨hr.trans (Int.ofNat_le.mpr (card_le_card hr')), ?_⟩
  rw [mul_assoc, mul_sub (X.card : ℤ) (X.card : ℤ)]
  omega

/-- The cost of the points outside a low-loss coset. The high losses are
at least `l`, and the starting row misses at most `k+3` partners. -/
theorem outlier_charges (h : SmoothBudget κ A k D)
    {p : G} (hp : (missingRow κ A p).card ≤ k + 3) {b l : ℕ}
    (hb : b < A.card) (hl : ∀ g, b < (lostBy A g).card → l ≤ (lostBy A g).card)
    (hk : k + 3 ≤ l) :
    let e := ((A \ shortCoset A b p).card : ℤ)
    e * ((l : ℤ) - 2 * k - 4) ≤ 2 * ((A.card : ℤ) + k - 4) ∧
    2 * e * ((l : ℤ) - 2 * k - 4) - e * (e - 1) ≤ 2 * ((A.card : ℤ) + k - 4) := by
  have hx : ∀ x ∈ A \ shortCoset A b p, l - (k + 3) ≤ (missingRow κ A x).card := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    have ha := hl (x - p) (lt_of_not_ge fun h => hn ((mem_shortCoset hb).mpr h))
    have hh := card_lostBy_sub_le_rows κ A p x
    omega
  have hq := h.row_charges sdiff_subset hx
  rw [show ((l - (k + 3) : ℕ) : ℤ) - k - 1 = (l : ℤ) - 2 * k - 4 by omega] at hq
  have := h.card
  dsimp only
  omega

end Orchard.SmoothBudget

#print axioms Orchard.SmoothBudget.translation_defect_le
#print axioms Orchard.SmoothBudget.outlier_charges
