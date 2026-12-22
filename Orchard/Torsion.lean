import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-!
# Finite torsion sets

For the two small primes, elementary closure arguments suffice. A bound
of six on all finite subsets of the kernel of doubling improves to four.
A finite set of points annihilated by three lies in a finite set of such
points closed under addition.
-/

open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private structure Killed (n : ℕ) (H : Finset G) : Prop where
  zero : 0 ∈ H
  add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H
  torsion : ∀ x ∈ H, n • x = (0 : G)

omit [DecidableEq G] in
private theorem Killed.trivial (n : ℕ) : Killed n ({0} : Finset G) where
  zero := mem_singleton_self _
  add := by simp
  torsion := by simp

private theorem enlarge_two (T : Finset G) (ht : ∀ x ∈ T, (2 : ℕ) • x = 0)
    (H : Finset G) (hh : Killed 2 H) (hlt : H.card < T.card) :
    ∃ U : Finset G, Killed 2 U ∧ U.card = 2 * H.card := by
  obtain ⟨x, hx, hno⟩ := not_subset.mp (show ¬ T ⊆ H from fun h => hlt.not_ge (card_le_card h))
  have hx' := ht x hx
  have hxx := (two_nsmul x).symm.trans hx'
  let V := H.image (fun a => x+a)
  have hd : Disjoint H V := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have h₁ := hh.add _ hz _ ha
    rw [add_assoc, ← two_nsmul, hh.torsion _ ha, add_zero] at h₁
    exact hno h₁
  have hc : V.card = H.card :=
    card_image_of_injective _ fun _ _ he => add_left_cancel he
  have hi (a : G) (ha : a ∈ H) : x+a ∈ V := mem_image_of_mem _ ha
  refine ⟨H ∪ V, ⟨mem_union_left _ hh.zero, ?_, ?_⟩,
    by rw [card_union_of_disjoint hd, hc, two_mul]⟩
  · intro a ha b hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact mem_union_left _ (hh.add _ ha _ hb)
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      rw [add_left_comm]
      exact mem_union_right _ (hi _ (hh.add _ ha _ hc))
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      rw [add_assoc]
      exact mem_union_right _ (hi _ (hh.add _ hc _ hb))
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
      rw [add_add_add_comm, hxx, zero_add]
      exact mem_union_left _ (hh.add _ hc _ hd)
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact hh.torsion _ ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    rw [smul_add, hx', hh.torsion _ hc, add_zero]

theorem double_fibre_four
    (bound : ∀ U : Finset G, (∀ x ∈ U, (2 : ℕ) • x = 0) → U.card ≤ 6)
    (T : Finset G) (t : G) : (T.filter fun x => (2 : ℕ) • x = t).card ≤ 4 := by
  let F := T.filter fun x => (2 : ℕ) • x = t
  by_contra! h
  change 4 < F.card at h
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < F.card by omega)
  let K := F.image (fun x => x-p)
  have hc : K.card = F.card :=
    card_image_of_injective _ fun _ _ he => sub_left_inj.mp he
  have hk : ∀ x ∈ K, (2 : ℕ) • x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [smul_sub, (mem_filter.mp hy).2, (mem_filter.mp hp).2, sub_self]
  obtain ⟨U, hu, h₂⟩ := enlarge_two K hk {0} (Killed.trivial 2) (by rw [card_singleton]; omega)
  rw [card_singleton] at h₂
  obtain ⟨V, hv, h₄⟩ := enlarge_two K hk U hu (by omega)
  obtain ⟨W, hw, h₈⟩ := enlarge_two K hk V hv (by omega)
  have := bound W hw.torsion
  omega

private theorem Killed.extend_three {H : Finset G} (hh : Killed 3 H) {a : G}
    (ha : (3 : ℕ) • a = 0) : ∃ U : Finset G, Killed 3 U ∧ insert a H ⊆ U := by
  have ha' : a+a = -a := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [three_nsmul, add_assoc] using ha
  have hna : -a + -a = a := by rw [← neg_add, ha', neg_neg]
  let K : Finset G := {0,a,-a}
  have hk : Killed 3 K := by
    refine ⟨by simp [K], ?_, ?_⟩
    · intro x hx y hy
      simp only [K, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        simp [K, ha', hna]
    · intro x hx
      simp only [K, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [ha]
  let U := (H ×ˢ K).image fun x => x.1 + x.2
  have hi (p) (hp : p ∈ H) (q) (hq : q ∈ K) : p + q ∈ U :=
    mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩,rfl⟩
  refine ⟨U, ⟨by simpa using hi _ hh.zero _ hk.zero, ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨⟨p,q⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨r,s⟩, h', rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨hr,hs⟩ := mem_product.mp h'
    exact (add_add_add_comm p q r s).symm ▸ hi _ (hh.add _ hp _ hr) _ (hk.add _ hq _ hs)
  · intro x hx
    obtain ⟨⟨p,q⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp h
    rw [smul_add, hh.torsion _ hp, hk.torsion _ hq, add_zero]
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simpa using hi _ hh.zero x (by simp [K])
    · simpa using hi x h _ hk.zero

theorem triple_finite_closure (T : Finset G) (ht : ∀ x ∈ T, (3 : ℕ) • x = 0) :
    ∃ U : Finset G, T ⊆ U ∧ (∀ x ∈ U, (3 : ℕ) • x = 0) ∧
      ∀ x ∈ U, ∀ y ∈ U, -(x + y) ∈ U := by
  have hf : ∃ U : Finset G, Killed 3 U ∧ T ⊆ U := by
    induction T using Finset.induction_on with
    | empty => exact ⟨{0}, Killed.trivial 3, empty_subset _⟩
    | @insert a T _ ih =>
      obtain ⟨H, hh, hsub⟩ := ih (fun x hx => ht _ (mem_insert_of_mem hx))
      obtain ⟨U, hu, hi⟩ := hh.extend_three (ht a (mem_insert_self _ _))
      exact ⟨U, hu, (insert_subset_insert a hsub).trans hi⟩
  obtain ⟨U, hu, hsub⟩ := hf
  refine ⟨U, hsub, hu.torsion, ?_⟩
  intro x hx y hy
  have h := hu.add _ hx _ hy
  have he : (x+y)+(x+y) = -(x+y) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [three_nsmul, add_assoc] using hu.torsion _ h
  rw [← he]
  exact hu.add _ h _ h

end Orchard

#print axioms Orchard.double_fibre_four
#print axioms Orchard.triple_finite_closure
