import Orchard.MutualRepeats

/-!
# Pricing a whole family of occurrences at a fixed population

Only ordered pairs of different users are charged. The singleton
users obey Turán's bound, and each repeated user loses its diagonal
entry. Optimising the remaining quadratic over integers leaves a
penalty of (d−1)(d−2) above the ordinary excess cost, where d is
the positive excess over the reference population.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Mutual

def margin (z v : ℕ) := 2*v*(v-z) + (v-z-1)*(v-z-2)

theorem margin_mono (z : ℕ) {u v : ℕ} (h : u ≤ v) : margin z u ≤ margin z v := by
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.sub_le_sub_right h z))
    (Nat.mul_le_mul (by omega) (by omega))

theorem margin_zero {z v : ℕ} (h : v ≤ z) : margin z v = 0 := by
  simp [margin,Nat.sub_eq_zero_of_le h]

theorem margin_bound {e v x m z : ℕ} (hx : x ≤ v) (hm : 2*v ≤ m+x)
    (he : 3*e+x*x+3*v ≤ 3*v*v+3*x) : 3*e ≤ 2*z*m+margin z v := by
  have h₁ := Int.ofNat_le.mpr (Nat.mul_le_mul_left z hm)
  have h₂ := Int.ofNat_le.mpr he
  have hd : (v:ℤ)-z ≤ ↑(v-z : ℕ) := by omega
  have h₃ := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg v)
  push_cast at h₁ h₂
  apply Int.ofNat_le.mp
  rw [margin]
  push_cast
  by_cases ht : z+2 ≤ v
  · have hp : 0 ≤ ((x:ℤ)-z-1)*(x-z-2) := by
      rcases le_or_gt x (z+1) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact mul_nonneg (by omega) (by omega)
    rw [show ((v-z-1 : ℕ):ℤ)=(v:ℤ)-z-1 by omega,
      show ((v-z-2 : ℕ):ℤ)=(v:ℤ)-z-2 by omega]
    linarith only [h₁,h₂,h₃,hp]
  have hp : 0 ≤ ((v:ℤ)-x)*(2*z+3-v-x) := mul_nonneg (by omega) (by omega)
  have hq : 0 ≤ ((v-z-1 : ℕ):ℤ)*((v-z-2 : ℕ):ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  linarith only [h₁,h₂,h₃,hp,hq]

variable {α β : Type*} {L : Finset α} {χ : α → ℤ} {R : α → α → Prop}

theorem Rules.bill (h : Rules L χ R) (W : Finset β) (user : α → β) (E : Finset (β × β))
    (hw : ∀ u ∈ L, user u ∈ W)
    (he : ∀ p ∈ E, ∃ u ∈ L, ∃ v ∈ L, user u = p.1 ∧ user v = p.2 ∧ R u v)
    (hn : ∀ p ∈ E, p.1 ≠ p.2) (z : ℕ) :
    3*E.card ≤ 2*z*L.card+margin z W.card := by
  let V := L.image user
  let X := singles L user
  have hv : V ⊆ W := image_subset_iff.mpr hw
  have hx : X ⊆ V := filter_subset _ _
  have hp : E ⊆ V ×ˢ V := by
    intro p h
    obtain ⟨u,hu,v,hv,hu',hv',_⟩ := he p h
    exact mem_product.mpr ⟨mem_image.mpr ⟨u,hu,hu'⟩,mem_image.mpr ⟨v,hv,hv'⟩⟩
  have hd : (V \ X).diag ⊆ V ×ˢ V := by
    intro p h
    obtain ⟨h₀,h₁⟩ := mem_diag.mp h
    have h₂ := (mem_sdiff.mp h₀).1
    exact mem_product.mpr ⟨h₂,h₁ ▸ h₂⟩
  have ht : Disjoint (E ∪ X ×ˢ X) (V \ X).diag := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨h₀,h₁⟩ := mem_diag.mp hp'
    rcases mem_union.mp hp with h|h
    · exact hn _ h h₁
    exact (mem_sdiff.mp h₀).2 (mem_product.mp h).1
  have ha := card_le_card (union_subset (union_subset hp (product_subset_product hx hx)) hd)
  have hb := card_union_add_card_inter E (X ×ˢ X)
  rw [card_union_of_disjoint ht,diag,card_map,card_sdiff_of_subset hx,card_product] at ha
  rw [card_product] at hb
  have hu : 3*(E ∩ (X ×ˢ X)).card ≤ 2*X.card*X.card := h.single_block user E he
  have hs : 2*V.card ≤ L.card+X.card := singles_cost L user
  refine le_trans (margin_bound (card_le_card hx) hs ?_)
    (Nat.add_le_add_left (margin_mono z (card_le_card hv)) _)
  rw [mul_assoc 2] at hu
  rw [mul_assoc 3]
  omega

end Orchard.Mutual

#print axioms Orchard.Mutual.margin_bound
#print axioms Orchard.Mutual.Rules.bill
