import Orchard.ArcBox

/-!
# Rigidity of a family of almost preserving reflections

Write p for the number of preserving rows. Composing a failed
reflection with two preserving ones produces p failures in its own
row. Hence a positive total loss is at least the row count minus
one. If the preserving family is larger than half the original set,
any two reflected translates intersect, which gives ternary closure.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ x y z : G} {X Y : Finset G}

def arcBreaks (κ : G) (X : Finset G) (y : G) :=
  X.filter fun x => arcRefl κ y x ∉ X

theorem arcBreaks_sum (κ : G) (X Y : Finset G) :
    (X.card:ℤ)*Y.card - arcN κ Y X X = ∑ y ∈ Y, ((arcBreaks κ X y).card:ℤ) := by
  have he (y : G) : (X.card:ℤ) - arcN κ {y} X X = (arcBreaks κ X y).card := by
    rw [sub_eq_iff_eq_add,arcN_row,add_comm,← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (s := X)
      (fun x => arcRefl κ y x ∈ X)).symm
  simp_rw [← he]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← arcN_rows,mul_comm]

theorem arc_preserve
    (hl : (X.card:ℤ)*Y.card - arcN κ Y X X < (Y.card:ℤ)-1) :
    ∀ y ∈ Y, ∀ x ∈ X, arcRefl κ y x ∈ X := by
  let P := Y.filter fun z => ∀ x ∈ X, arcRefl κ z x ∈ X
  let N := Y \ P
  have hp : P ⊆ Y := filter_subset _ _
  have hn : N ⊆ Y := sdiff_subset
  have h₀ := card_sdiff_add_card_eq_card hp
  change N.card + P.card = Y.card at h₀
  rw [arcBreaks_sum] at hl
  have hcost {q : ℤ} (hq : ∀ y ∈ N, q ≤ (arcBreaks κ X y).card) :
      (N.card:ℤ)*q < (Y.card:ℤ)-1 := by
    have hs := sum_le_sum (s := N) hq
    rw [sum_const,nsmul_eq_mul] at hs
    exact lt_of_le_of_lt (hs.trans (sum_le_sum_of_subset_of_nonneg hn
      (fun _ _ _ => Int.natCast_nonneg _))) hl
  have bad (y : G) (hy : y ∈ N) : (arcBreaks κ X y).Nonempty := by
    obtain ⟨hy,hp⟩ := mem_sdiff.mp hy
    by_contra he
    exact hp (mem_filter.mpr ⟨hy,fun x hx => by
      by_contra hn; exact he ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩⟩)
  have h₁ := hcost (q := 1) fun y hy => by
    have := card_pos.mpr (bad y hy)
    omega
  rw [mul_one] at h₁
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have h₂ := hcost (q := P.card) (by
    intro y hy
    obtain ⟨z,hz⟩ := bad y hy
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    have keep := (mem_filter.mp hp).2
    apply Int.ofNat_le.mpr
    refine card_le_card_of_injOn (fun t => arcRefl κ p (arcRefl κ t z)) ?_ ?_
    · intro t ht
      have ht := (mem_filter.mp (show t ∈ P from ht)).2
      refine mem_filter.mpr ⟨keep _ (ht _ hz),?_⟩
      intro he
      apply hn
      have hs := keep _ (ht _ he)
      rw [show arcRefl κ p (arcRefl κ t (arcRefl κ y (arcRefl κ p (arcRefl κ t z)))) =
        arcRefl κ y z by unfold arcRefl; abel] at hs
      exact hs
    intro t _ u _ he
    have htu := arcRefl_inj κ p he
    unfold arcRefl at htu
    exact add_right_cancel (sub_right_inj.mp htu))
  intro y hy x hx
  by_contra he
  have hh : y ∈ N := mem_sdiff.mpr ⟨hy,fun hm => he ((mem_filter.mp hm).2 x hx)⟩
  have h₃ := mul_nonneg (show 0 ≤ (N.card:ℤ)-1 by have := card_pos.mpr ⟨y,hh⟩; omega)
    (show 0 ≤ (P.card:ℤ)-1 by omega)
  have h₄ := congrArg (Nat.cast : ℕ → ℤ) h₀
  rw [Nat.cast_add] at h₄
  linarith only [h₂,h₃,h₄]

theorem arc_ternary
    (hp : ∀ y ∈ Y, ∀ x ∈ X, arcRefl κ y x ∈ X)
    (hsize : (X.card:ℤ) < 2*Y.card) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    x+y-z ∈ X := by
  let F := fun u => Y.image (arcRefl κ u)
  have hsub {u : G} (hu : u ∈ X) : F u ⊆ X := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    simpa only [arcRefl,add_comm v u] using hp _ hv _ hu
  have hc (u : G) : (F u).card = Y.card := card_image_of_injective _ (arcRefl_inj _ _)
  have hs := card_le_card (union_subset (hsub hx) (hsub hz))
  have hm := card_union_add_card_inter (F x) (F z)
  rw [hc,hc] at hm
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (F x ∩ F z).card by omega)
  obtain ⟨ht,ht'⟩ := mem_inter.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,he⟩ := mem_image.mp ht'
  have h₁ : z+v=x+u := sub_right_inj.mp he
  have h₂ := hp _ hu _ (hp _ hv _ hy)
  rw [show arcRefl κ u (arcRefl κ v y) = x+y-z by
    unfold arcRefl
    rw [show v = x+u-z by rw [← h₁]; abel]
    abel] at h₂
  exact h₂

end Orchard

#print axioms Orchard.arc_preserve
#print axioms Orchard.arc_ternary
