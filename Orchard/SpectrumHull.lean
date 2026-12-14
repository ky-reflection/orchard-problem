import Orchard.SpectrumClosure
import Orchard.SpectrumEstimate

/-!
# Transporting the spectral bound to an arbitrary ambient group

Translate the finite completion hull to an actual finite subgroup.
The successful completions, all row losses, and the total number of
failures are preserved by the same change of coordinates.
-/

namespace Orchard

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
  {κ : G} {k : H} {A B : Finset G} {b d : ℕ}

theorem missingRow_image (f : H → G) (hf : Function.Injective f)
    (he : ∀ x y, f (k - (x+y)) = κ - (f x + f y)) (T : Finset H) (x : H) :
    missingRow κ (T.image f) (f x) = (missingRow k T x).image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [← he, hf.mem_finset_image] at hn
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz, hn⟩)
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    rw [← he, hf.mem_finset_image, hf.mem_finset_image]
    exact ⟨hz, hn⟩

theorem card_missingPairs_image (f : H → G) (hf : Function.Injective f)
    (he : ∀ x y, f (k - (x+y)) = κ - (f x + f y)) (T : Finset H) :
    (missingPairs κ (T.image f)).card = (missingPairs k T).card := by
  rw [card_missingPairs_eq_sum, card_missingPairs_eq_sum, sum_image hf.injOn]
  apply sum_congr rfl
  intro x _
  rw [missingRow_image f hf he, card_image_of_injective _ hf]

/-- All elements of the model group occur as completions of pivot pairs. -/
theorem spectral_parametrized [Fintype H] (f : H → G) (hf : Function.Injective f)
    (he : ∀ x y, f (k - (x+y)) = κ - (f x + f y))
    (hfull : completionHull κ A = univ.image f)
    (hA : A ⊆ completionHull κ A) (hB : B ⊆ completionHull κ A)
    (hd : 3*b < A.card) (ha : ∀ x ∈ A, (missingRow κ A x).card ≤ b)
    (hb : ∀ x ∈ A, (missingRow κ B x).card ≤ d) :
    OrchardSpectrum.Spectral B.card (completionHull κ A \ B).card d (missingPairs κ B).card := by
  let X := univ.filter fun x => f x ∈ A
  let Y := univ.filter fun y => f y ∈ B
  have him (T : Finset G) (ht : T ⊆ completionHull κ A) :
      (univ.filter fun x => f x ∈ T).image f = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    · intro hz
      have hm := ht hz
      rw [hfull] at hm
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have hx : X.image f = A := him A hA
  have hy : Y.image f = B := him B hB
  have hgen (z : H) : ∃ x ∈ X, ∃ y ∈ X, k - (x+y) = z := by
    have hz : f z ∈ completionHull κ A := by rw [hfull]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨a, ha, c, hc, heq⟩ := mem_completionHull.mp hz
    rw [← hx] at ha hc
    obtain ⟨x, hx', rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hc
    exact ⟨x, hx', y, hy', hf ((he x y).trans heq)⟩
  have hcard : X.card = A.card := by rw [← hx, card_image_of_injective _ hf]
  have h₁ (x : H) (hm : x ∈ X) : (missingRow k X x).card ≤ b := by
    have ht := ha (f x) (mem_filter.mp hm).2
    rw [← hx, missingRow_image f hf he, card_image_of_injective _ hf] at ht
    exact ht
  have h₂ (x : H) (hm : x ∈ X) : (missingRow k Y x).card ≤ d := by
    have ht := hb (f x) (mem_filter.mp hm).2
    rw [← hy, missingRow_image f hf he, card_image_of_injective _ hf] at ht
    exact ht
  rw [card_sdiff_of_subset hB, hfull, ← hy, card_missingPairs_image f hf he,
    card_image_of_injective _ hf, card_image_of_injective _ hf, card_univ]
  exact spectral_of_completions (by omega) h₁ h₂ hgen

/-- No finiteness assumption is needed on the smooth group. -/
theorem spectral_of_hull (hd : 3*b < A.card) (ha : ∀ x ∈ A, (missingRow κ A x).card ≤ b)
    (hB : B ⊆ completionHull κ A) (hb : ∀ x ∈ A, (missingRow κ B x).card ≤ d) :
    OrchardSpectrum.Spectral B.card (completionHull κ A \ B).card d (missingPairs κ B).card := by
  obtain ⟨hA, hc⟩ := completionHull_closed hd ha
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨H, hH, k, hk, hfull⟩ := hc.recenter (hA hp)
  let f := fun x : H => (x : G) + p
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (add_right_cancel h)
  have he (x y : H) : f (k - (x+y)) = κ - (f x + f y) := by
    change (k : G) - ((x : G) + (y : G)) + p =
      κ - ((x : G) + p + ((y : G) + p))
    rw [hk]
    abel
  exact spectral_parametrized f hf he hfull hA hB hd ha hb

/-- Refill every original smooth label in the hull. The coefficient uses
the original row bound, with no charge for the labels removed initially. -/
theorem spectral_refill (hsub : A ⊆ B) (hd : 3*(d + (B \ A).card) < A.card)
    (hr : ∀ x ∈ A, (missingRow κ B x).card ≤ d) :
    let C := completionHull κ A
    CompletionClosed κ C ∧ A ⊆ C ∧
    OrchardSpectrum.Spectral (B ∩ C).card (C \ B).card d (missingPairs κ (B ∩ C)).card := by
  intro C
  have ha (x : G) (hx : x ∈ A) : (missingRow κ A x).card ≤ d + (B \ A).card :=
    (card_missingRow_trim κ x hsub).trans (Nat.add_le_add_right (hr x hx) _)
  obtain ⟨hA, hc⟩ := completionHull_closed hd ha
  have hb (x : G) (hx : x ∈ A) : (missingRow κ (B ∩ C) x).card ≤ d :=
    (card_le_card (hc.missingRow_inter_subset (hA hx) B)).trans (hr x hx)
  have ht := spectral_of_hull hd ha inter_subset_right hb
  rw [sdiff_inter_self_right] at ht
  exact ⟨hc, hA, ht⟩

end Orchard

#print axioms Orchard.card_missingPairs_image
#print axioms Orchard.spectral_parametrized
#print axioms Orchard.spectral_of_hull
#print axioms Orchard.spectral_refill
