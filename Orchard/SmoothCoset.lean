import Orchard.SmoothTranslation

/-!
# Short translations form a finite subgroup

A gap above the loss cutoff gives closure under addition. Every short
translation occurs as a difference in the finite set. Counting pairs
from a retained member to a hole gives a bound on the number of holes.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s C : Finset G} {k : ℕ}

/-- A loss at most twice the cutoff is already at most the cutoff. -/
structure TranslationGap (s : Finset G) (k : ℕ) : Prop where
  small : k < s.card
  gap : ∀ g : G, (lostBy s g).card ≤ 2 * k → (lostBy s g).card ≤ k

def shortTranslations (s : Finset G) (k : ℕ) : Finset G :=
  ((s ×ˢ s).image fun a => a.1 - a.2).filter fun g => (lostBy s g).card ≤ k

theorem mem_shortTranslations (hk : k < s.card) {g : G} :
    g ∈ shortTranslations s k ↔ (lostBy s g).card ≤ k := by
  rw [shortTranslations, mem_filter, and_iff_right_iff_imp]
  intro h
  have he : (s.filter fun x => x + g ∈ s).card + (lostBy s g).card = s.card :=
    card_filter_add_card_filter_not _
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (s.filter fun x => x + g ∈ s).card by omega)
  obtain ⟨hx, hg⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨(x + g, x), mem_product.mpr ⟨hg, hx⟩, add_sub_cancel_left _ _⟩

def TranslationGap.subgroup (h : TranslationGap s k) : AddSubgroup G where
  carrier := {g | (lostBy s g).card ≤ k}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    apply h.gap
    exact (card_lostBy_add s x y).trans ((Nat.add_le_add hx hy).trans_eq (two_mul k).symm)
  neg_mem' := by
    intro x hx
    change (lostBy s (-x)).card ≤ k
    rwa [card_lostBy_neg]

theorem TranslationGap.mem_subgroup (h : TranslationGap s k) {g : G} :
    g ∈ h.subgroup ↔ (lostBy s g).card ≤ k := Iff.rfl

theorem TranslationGap.finite (h : TranslationGap s k) : (h.subgroup : Set G).Finite := by
  apply (shortTranslations s k).finite_toSet.subset
  intro g hg
  exact (mem_shortTranslations h.small).mpr hg

/-- The translate through `p`, presented as a finset for counting. -/
def shortCoset (s : Finset G) (k : ℕ) (p : G) : Finset G :=
  (shortTranslations s k).image fun g => g + p

theorem mem_shortCoset (hk : k < s.card) {p x : G} :
    x ∈ shortCoset s k p ↔ (lostBy s (x - p)).card ≤ k := by
  rw [shortCoset, mem_image, ← mem_shortTranslations hk]
  exact ⟨fun ⟨g, hg, he⟩ => (eq_sub_iff_add_eq.mpr he) ▸ hg,
    fun h => ⟨_, h, sub_add_cancel _ _⟩⟩

theorem card_shortCoset (s : Finset G) (k : ℕ) (p : G) :
    (shortCoset s k p).card = (shortTranslations s k).card :=
  card_image_of_injective _ fun _ _ h => add_right_cancel h

/-- The ternary closure property of a coset, including the empty case. -/
def SubAddClosed (C : Finset G) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x - y + z ∈ C

theorem TranslationGap.diff_mem (h : TranslationGap s k) {p x y : G}
    (hx : x ∈ shortCoset s k p) (hy : y ∈ shortCoset s k p) :
    x - y ∈ shortTranslations s k := by
  rw [mem_shortTranslations h.small, ← h.mem_subgroup]
  rw [show x - y = (x - p) - (y - p) by abel]
  exact h.subgroup.sub_mem ((mem_shortCoset h.small).mp hx) ((mem_shortCoset h.small).mp hy)

theorem TranslationGap.subAddClosed (h : TranslationGap s k) (p : G) :
    SubAddClosed (shortCoset s k p) := by
  intro x hx y hy z hz
  rw [mem_shortCoset h.small, ← h.mem_subgroup, add_sub_assoc]
  exact h.subgroup.add_mem ((mem_shortTranslations h.small).mp (h.diff_mem hx hy))
    ((mem_shortCoset h.small).mp hz)

/-- Each difference from a retained member to a hole has at most `k` representations. -/
theorem TranslationGap.card_holes (h : TranslationGap s k) (p : G) :
    (s ∩ shortCoset s k p).card * (shortCoset s k p \ s).card ≤
      (shortCoset s k p).card * k := by
  rw [← card_product, card_shortCoset, Nat.mul_comm _ k]
  apply card_le_mul_card_image_of_maps_to (f := fun a : G × G => a.2 - a.1)
  · intro a ha
    obtain ⟨hx, hy⟩ := mem_product.mp ha
    exact h.diff_mem (mem_sdiff.mp hy).1 (mem_inter.mp hx).2
  · intro g hg
    refine le_trans ?_ ((mem_shortTranslations h.small).mp hg)
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨hp, he⟩ := mem_filter.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      refine mem_lostBy.mpr ⟨(mem_inter.mp hx).1, ?_⟩
      rw [← he, add_sub_cancel]
      exact (mem_sdiff.mp hy).2
    · intro a ha b hb he
      have ea := (mem_filter.mp ha).2
      have eb := (mem_filter.mp hb).2
      exact Prod.ext he (sub_left_inj.mp (show a.2 - b.1 = b.2 - b.1 by rw [← he, ea, he, eb]))

omit [DecidableEq G] in
theorem SubAddClosed.completionClosed_of_one (h : SubAddClosed C) {κ x y : G}
    (hx : x ∈ C) (hy : y ∈ C) (hz : κ - (x + y) ∈ C) :
    CompletionClosed κ C := by
  intro a ha b hb
  rw [show κ - (a + b) = (κ - (x + y) - a + x) - b + y by abel]
  exact h _ (h _ hz _ ha _ hx) _ hb _ hy

omit [DecidableEq G] in
theorem CompletionClosed.mem_completion_iff {κ x y : G}
    (h : CompletionClosed κ C) (hx : x ∈ C) : κ - (x + y) ∈ C ↔ y ∈ C := by
  refine ⟨fun hz => ?_, h _ hx _⟩
  rw [show y = κ - (x + (κ - (x + y))) by abel]
  exact h _ hx _ hz

end Orchard

#print axioms Orchard.TranslationGap.finite
#print axioms Orchard.TranslationGap.subAddClosed
#print axioms Orchard.TranslationGap.card_holes
#print axioms Orchard.SubAddClosed.completionClosed_of_one
