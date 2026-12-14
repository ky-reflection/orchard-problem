import Orchard.PencilMeans
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting disjoint gaps by their Cauchy directions

An unequal split uses one reading at its intermediate direction,
whereas an equal split uses two. The sextic and cubic root bounds
give six readings in either case. No upper cutoff is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {α : Type*} {M : Finset α} {j : α → Bool → ℕ} {p : PencilProfile}

/-- The end directions of each open gap. The two root paths have
increments in the ratio specified by the two positive jumps. -/
structure PencilGaps (p : PencilProfile) (M : Finset α) (j : α → Bool → ℕ) where
  lower : α → ℝ
  upper : α → ℝ
  positive : ∀ m ∈ M, ∀ b, 0 < j m b
  disjoint : ∀ m ∈ M, ∀ n ∈ M, m ≠ n →
    Disjoint (Set.Ioo (lower m) (upper m)) (Set.Ioo (lower n) (upper n))
  gap : ∀ m ∈ M, p.Gap (j m false) (j m true) (lower m) (upper m)

namespace PencilGaps

variable (g : PencilGaps p M j)
include g

theorem witnesses : ∃ f : α → ℝ, Set.InjOn f ↑M ∧
    ∀ m ∈ M, ∀ b : Bool, p.Hits (j m b) (j m (!b)) (f m) := by
  have ht (m : α) (hm : m ∈ M) := (g.gap m hm).hit
    (by exact_mod_cast g.positive _ hm false) (by exact_mod_cast g.positive _ hm true)
  let f (m : α) := if h : m ∈ M then Classical.choose (ht m h) else 0
  have hf (m : α) (hm : m ∈ M) :
      f m ∈ Set.Ioo (g.lower m) (g.upper m) ∧ p.Hits (j m false) (j m true) (f m) := by
    rw [show f m = Classical.choose (ht m hm) by simp [f,hm]]
    exact Classical.choose_spec (ht m hm)
  refine ⟨f,?_,?_⟩
  · intro m hm n hn he
    by_contra hne
    exact Set.disjoint_left.mp (g.disjoint _ hm _ hn hne) (hf _ hm).1 (he.symm ▸ (hf _ hn).1)
  intro m hm b
  cases b
  · exact (hf m hm).2
  exact p.hits_swap (hf m hm).2

theorem split_bound {T : Finset (α × Bool)} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ x ∈ T, x.1 ∈ M ∧ j x.1 x.2 = a ∧ j x.1 (!x.2) = b) : T.card ≤ 6 := by
  obtain ⟨f,hinj,hf⟩ := g.witnesses
  let F : α × Bool → ℝ := fun x => f x.1
  let S := T.image F
  have hS := p.hit_bound (a := a) (b := b) (by exact_mod_cast ha) (by exact_mod_cast hb) S
    (by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hm,rfl,rfl⟩ := hs _ hx
      exact hf _ hm _)
  simp only [Nat.cast_inj] at hS
  split at hS
  · have hT : T.card ≤ (S ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun x : α × Bool => (F x,x.2))
      · exact fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
      intro x hx y hy he
      exact Prod.ext (hinj (hs _ hx).1 (hs _ hy).1 (Prod.mk.inj he).1) (Prod.mk.inj he).2
    rw [card_product,card_univ,Fintype.card_bool] at hT
    omega
  rename_i hne
  refine (card_le_card_of_injOn F (fun x hx => mem_image_of_mem _ hx) ?_).trans hS
  rintro ⟨m,u⟩ hm ⟨n,v⟩ hn he
  obtain ⟨hm,hu,hu'⟩ := hs _ hm
  obtain ⟨hn,hv,hv'⟩ := hs _ hn
  have hmn : m=n := hinj hm hn he
  subst n
  cases u <;> cases v
  · rfl
  · exact False.elim (hne (hu.symm.trans hv'))
  · exact False.elim (hne (hu.symm.trans hv'))
  · rfl

theorem cost_bound (i : ℕ) :
    (M.filter fun m => j m false+j m true=i).card ≤ 3*(i-1) := by
  let T := (M.filter fun m => j m false+j m true=i) ×ˢ (univ : Finset Bool)
  let F : α × Bool → ℕ := fun x => j x.1 x.2
  have hx (x : α × Bool) (hm : x ∈ T) :
      x.1 ∈ M ∧ F x ∈ Ico 1 i ∧ j x.1 (!x.2) = i-F x := by
    obtain ⟨hm,hj⟩ := mem_filter.mp (mem_product.mp hm).1
    have h₁ := g.positive _ hm false
    have h₂ := g.positive _ hm true
    refine ⟨hm,?_⟩
    rcases x with ⟨m,b⟩
    dsimp only at hj h₁ h₂
    cases b <;> simp only [mem_Ico,F,Bool.not_true,Bool.not_false] <;> omega
  have ht : T.card ≤ 6 * (Ico 1 i).card := by
    apply card_le_mul_card_image_of_maps_to (f := F) (fun x hh => (hx x hh).2.1)
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
    apply g.split_bound (a := a) (b := i-a) ha (by omega)
    intro x hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    exact ⟨(hx _ hm).1,he,he ▸ (hx _ hm).2.2⟩
  rw [Nat.card_Ico,show T = _ ×ˢ _ by rfl,card_product,card_univ,Fintype.card_bool] at ht
  omega

end PencilGaps
end Orchard

#print axioms Orchard.PencilGaps.witnesses
#print axioms Orchard.PencilGaps.split_bound
#print axioms Orchard.PencilGaps.cost_bound
