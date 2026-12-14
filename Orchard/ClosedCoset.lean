import Orchard.CycleCount
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Abel

/-!
# Counting triples on a complete coset

The ambient additive group can be infinite. A nonempty finite set closed
under completion is a translate of a finite subgroup. After translating,
the full-group count applies with a shifted target sum. Only the fibre
over the original target sum is needed for the bound on flexes.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s : Finset G}

/-- Closure includes the repeated pair `(x,x)`. -/
def CompletionClosed (κ : G) (s : Finset G) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, κ - (x + y) ∈ s

/-- Ordered pairs extending to a triple of distinct members of `s` with sum `κ`. -/
def completionPairs (κ : G) (s : Finset G) : Finset (G × G) :=
  (s ×ˢ s).filter fun x => κ - (x.1 + x.2) ∈ s ∧ x.1 ≠ x.2 ∧
    κ - (x.1 + x.2) ≠ x.1 ∧ κ - (x.1 + x.2) ≠ x.2

@[simp] theorem mem_completionPairs {x : G × G} :
    x ∈ completionPairs κ s ↔ x.1 ∈ s ∧ x.2 ∈ s ∧ κ - (x.1 + x.2) ∈ s ∧
      x.1 ≠ x.2 ∧ κ - (x.1 + x.2) ≠ x.1 ∧ κ - (x.1 + x.2) ≠ x.2 := by
  simp only [completionPairs, mem_filter, mem_product, and_assoc]

/-- Flexes solve the tripling equation. -/
def flexes (κ : G) (s : Finset G) : Finset G :=
  s.filter fun x => (3 : ℕ) • x = κ

@[simp] theorem mem_flexes {x : G} :
    x ∈ flexes κ s ↔ x ∈ s ∧ κ - (x + x) = x := by
  rw [flexes, mem_filter, sub_eq_iff_eq_add, three_nsmul, eq_comm (a := κ)]

omit [DecidableEq G] in
theorem completionClosed_univ [Fintype G] (κ : G) :
    CompletionClosed κ (univ : Finset G) :=
  fun _ _ _ _ => mem_univ _

/-- Choose any member as origin. The new target sum is `κ - 3 • p`. -/
theorem CompletionClosed.recenter (hs : CompletionClosed κ s) {p : G} (hp : p ∈ s) :
    ∃ (H : AddSubgroup G) (_ : Fintype H) (k : H),
      (k : G) = κ - (p + p) - p ∧ s = univ.image (fun x : H => (x : G) + p) := by
  let H : AddSubgroup G := {
    carrier := {x | x + p ∈ s}
    zero_mem' := by simpa using hp
    add_mem' := by
      intro x y hx hy
      change x + y + p ∈ s
      rw [show x + y + p = κ - ((κ - ((x + p) + (y + p))) + p) by abel]
      exact hs _ (hs _ hx _ hy) _ hp
    neg_mem' := by
      intro x hx
      change -x + p ∈ s
      rw [show -x + p = κ - ((κ - (p + p)) + (x + p)) by abel]
      exact hs _ (hs _ hp _ hp) _ hx }
  let hH : Fintype H := Fintype.ofFinset (s.image fun x => x - p) (by
    intro x
    change x ∈ s.image (fun y => y - p) ↔ x + p ∈ s
    simp [sub_eq_iff_eq_add])
  let k : H := ⟨κ - (p + p) - p, by
    change κ - (p + p) - p + p ∈ s
    simpa using hs _ hp _ hp⟩
  refine ⟨H, hH, k, rfl, ?_⟩
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨⟨x - p, show x - p + p ∈ s by simpa⟩, mem_univ _, sub_add_cancel _ _⟩
  · intro hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact a.property

/-- Translation by the difference of two coset members has order dividing the coset size. -/
theorem CompletionClosed.card_nsmul_sub (hs : CompletionClosed κ s)
    {x y : G} (hx : x ∈ s) (hy : y ∈ s) : s.card • (x - y) = 0 := by
  obtain ⟨H, hH, k, _, he⟩ := hs.recenter hy
  have hf : Function.Injective (fun a : H => (a : G) + y) :=
    fun _ _ h => Subtype.ext (add_right_cancel h)
  rw [he] at hx ⊢
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  rw [add_sub_cancel_right, card_image_of_injective _ hf, card_univ]
  exact_mod_cast congrArg (fun z : H => (z : G)) (card_nsmul_eq_zero (x := a))

/-- A fibre with at most three members has at most `gcd(3, |s|)` members on a closed coset. -/
theorem CompletionClosed.card_flexes_le_gcd (hs : CompletionClosed κ s)
    (h₃ : (flexes κ s).card ≤ 3) :
    (flexes κ s).card ≤ Nat.gcd 3 s.card := by
  by_cases hd : 3 ∣ s.card
  · rwa [Nat.gcd_eq_left hd]
  have hg := (Nat.prime_three.coprime_iff_not_dvd.mpr hd).gcd_eq_one
  rw [hg, card_le_one]
  intro x hx y hy
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  have ht : (3 : ℕ) • (x - y) = 0 := by rw [nsmul_sub, ex, ey, sub_self]
  have h := gcd_nsmul_eq_zero.mpr ⟨ht, hs.card_nsmul_sub hx hy⟩
  rwa [hg, one_smul, sub_eq_zero] at h

/-- Transfer the full-group identity along any injective parametrization preserving completion. -/
theorem card_completionPairs_parametrized {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (k : H) (f : H → G) (hf : Function.Injective f)
    (hc : ∀ x y, f (k - (x + y)) = κ - (f x + f y)) :
    (completionPairs κ (univ.image f)).card + 3 * (univ.image f).card =
      (univ.image f).card * (univ.image f).card + 2 * (flexes κ (univ.image f)).card := by
  have hp : (completionPairs κ (univ.image f)).card =
      ((univ : Finset (H × H)).filter fun x =>
        x.1 ≠ x.2 ∧ k - (x.1 + x.2) ≠ x.1 ∧ k - (x.1 + x.2) ≠ x.2).card := by
    symm
    apply card_bij (fun a _ => (f a.1, f a.2))
    · intro a ha
      rw [mem_completionPairs]
      refine ⟨mem_image_of_mem f (mem_univ _), mem_image_of_mem f (mem_univ _), ?_, ?_⟩
      · rw [← hc]
        exact mem_image_of_mem f (mem_univ _)
      · simpa only [← hc, ne_eq, hf.eq_iff] using (mem_filter.mp ha).2
    · intro a _ b _ h
      exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
    · rintro ⟨x, y⟩ h
      obtain ⟨hx, hy, _, hd⟩ := mem_completionPairs.mp h
      obtain ⟨a, _, rfl⟩ := mem_image.mp (show x ∈ univ.image f from hx)
      obtain ⟨b, _, rfl⟩ := mem_image.mp (show y ∈ univ.image f from hy)
      refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      simpa only [← hc, ne_eq, hf.eq_iff] using hd
  have ht : (flexes κ (univ.image f)).card =
      ((univ : Finset H).filter fun x => k - (x + x) = x).card := by
    symm
    apply card_bij (fun a _ => f a)
    · intro a ha
      rw [mem_flexes, ← hc, hf.eq_iff]
      exact ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ h => hf h
    · intro x hx
      obtain ⟨hm, he⟩ := mem_flexes.mp hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hm
      rw [← hc, hf.eq_iff] at he
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  rw [hp, ht, card_image_of_injective _ hf, card_univ]
  exact card_completion_pairs k

theorem CompletionClosed.card_completionPairs (hs : CompletionClosed κ s) :
    (completionPairs κ s).card + 3 * s.card =
      s.card * s.card + 2 * (flexes κ s).card := by
  rcases s.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he, completionPairs, flexes]
  obtain ⟨H, hH, k, hk, he⟩ := hs.recenter hp
  rw [he]
  apply card_completionPairs_parametrized k (fun a : H => (a : G) + p)
  · exact fun _ _ h => Subtype.ext (add_right_cancel h)
  · intro a b
    change (k : G) - ((a : G) + (b : G)) + p = κ - ((a : G) + p + ((b : G) + p))
    rw [hk]
    abel

theorem gcd_three (n : ℕ) :
    (Nat.gcd 3 n : ℤ) = if (n : ℤ) % 3 = 0 then 3 else 1 := by
  by_cases hd : 3 ∣ n
  · rw [Nat.gcd_eq_left hd, ite_eq_left (by omega)]
    rfl
  · rw [(Nat.prime_three.coprime_iff_not_dvd.mpr hd).gcd_eq_one, ite_eq_right (by omega)]
    rfl

/-- Six ordered pairs for each potential three-point line. -/
theorem CompletionClosed.card_completionPairs_le (hs : CompletionClosed κ s)
    (h₃ : (flexes κ s).card ≤ 3) :
    (completionPairs κ s).card ≤ 6 * formula s.card := by
  have h := hs.card_completionPairs
  have hb := hs.card_flexes_le_gcd h₃
  have hc := six_formula s.card
  rw [← gcd_three] at hc
  omega

end Orchard

#print axioms Orchard.CompletionClosed.recenter
#print axioms Orchard.CompletionClosed.card_flexes_le_gcd
#print axioms Orchard.CompletionClosed.card_completionPairs
#print axioms Orchard.CompletionClosed.card_completionPairs_le
