import Orchard.ArcWindow

/-!
# Parity charges for two disjoint classes

The same degree budget pays for the omitted labels, the selected
endpoint, and the extra cost of a doubly incident outside label.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b : G} {A U X Y : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcBudget

theorem two_classes (h : ArcBudget w κ A k D degree) (hx : X ⊆ A) (hy : Y ⊆ A)
    (hd : Disjoint X Y) {u v : ℤ} (hu : ∀ x ∈ X, u ≤ degree x) (hv : ∀ y ∈ Y, v ≤ degree y) :
    (X.card : ℤ) * w.parity u + (Y.card : ℤ) * w.parity v +
      (w.m - X.card - Y.card) * w.ep ≤ w.G := by
  have hs := union_subset hx hy
  have h₁ := sum_le_sum (s := X) fun x hm => h.rounded (hx hm) (hu _ hm)
  have h₂ := sum_le_sum (s := Y) fun y hm => h.rounded (hy hm) (hv _ hm)
  have h₃ := sum_le_sum (s := A \ (X ∪ Y)) fun x hm => h.mandatory (mem_sdiff.mp hm).1
  have ht := add_le_add h₃ (add_le_add h₁ h₂)
  rw [← sum_union hd, sum_sdiff hs, sum_const, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs), h.size, card_union_of_disjoint hd, Nat.cast_add,
    ← sub_sub] at ht
  rw [add_comm]
  exact ht.trans h.total

theorem excess_le (h : ArcBudget w κ A k D degree) {x : G} (hx : x ∈ A) :
    arcExcess w κ A x ≤ degree x := by
  have := h.row_bound hx
  have := h.internal x hx
  unfold arcExcess
  omega

end ArcBudget

def arcHeavy (w : OrchardFibre.Frame) (κ : G) (A O : Finset G) :=
  O.filter fun x => w.b+2 ≤ ((missingRow κ A x).card:ℤ)

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h hb

theorem outside_degree {x : G} (hx : x ∈ A \ arcInside U ψ a b) : w.d ≤ degree x := by
  have := h.outside hx
  have := hb.row_bound (mem_sdiff.mp hx).1
  unfold OrchardFibre.Frame.d
  omega

theorem omitted :
    ((A \ arcInside U ψ a b).card : ℤ) ≤ w.sMax :=
  (Int.ofNat_le.mpr (card_le_card (sdiff_subset_sdiff_right A h.cover))).trans (hb.omitted h.ready)

theorem price_limit :
    let s := ((A \ arcInside U ψ a b).card:ℤ)
    w.c + arcPrice w κ A a b ≤ min w.b (w.c+w.G-s*w.parity w.d-(w.m-s-1)*w.ep) := by
  intro s
  obtain ⟨x,hx,_,he⟩ := h.chosen
  have hx' := h.subset (mem_arcInside.mp hx).1
  have hy : ({x} : Finset G) ⊆ A := singleton_subset_iff.mpr hx'
  have hd : Disjoint (A \ arcInside U ψ a b) ({x} : Finset G) :=
    disjoint_singleton_right.mpr (fun hm => (mem_sdiff.mp hm).2 hx)
  have ht := hb.two_classes sdiff_subset hy hd (fun x hx => h.outside_degree hb hx)
    (v := arcPrice w κ A a b) (by
      intro y hy
      rw [mem_singleton.mp hy, he]
      exact hb.excess_le hx')
  rw [card_singleton, Nat.cast_one, one_mul] at ht
  have hp : arcPrice w κ A a b ≤ w.parity (arcPrice w κ A a b) := by
    unfold OrchardFibre.Frame.parity
    omega
  have hq := h.price.2
  unfold OrchardFibre.Frame.d at hq
  unfold s
  omega

theorem remote_quota :
    let O := A \ arcInside U ψ a b
    3*(O.card:ℤ) + (arcHeavy w κ A O).card < 2*w.a := by
  intro O
  let J := arcHeavy w κ A O
  have hO : O ⊆ A := sdiff_subset
  have hJ : J ⊆ O := filter_subset _ _
  have ht := hb.two_classes (hJ.trans hO) (sdiff_subset.trans hO) disjoint_sdiff_self_right
    (u := w.d+1) (v := w.d) (by
      intro x hx
      have := (mem_filter.mp hx).2
      have := hb.row_bound (hO (hJ hx))
      unfold OrchardFibre.Frame.d
      omega) (fun x hx => h.outside_degree hb (mem_sdiff.mp hx).1)
  rw [card_sdiff_of_subset hJ, Nat.cast_sub (card_le_card hJ),
    show w.m-J.card-((O.card:ℤ)-J.card) = w.m-O.card by omega] at ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_⟩ := h.ready
  exact hr _ _ (by omega) (h.omitted hb) (Int.ofNat_le.mpr (card_le_card hJ)) ht

theorem midpoint_test
    (hsize : w.a ≤ 2 * ((A \ arcInside U ψ a b).card:ℤ)) :
    9*((w.c+arcPrice w κ A a b)^2+(w.b+1)^2) < w.r^2 := by
  have hs := h.omitted hb
  have ht := h.price_limit hb
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := h.ready
  have hp : 0 ≤ w.c+arcPrice w κ A a b := by
    have := h.price.1
    unfold OrchardFibre.Frame.c
    omega
  have hh := (hm _ (by omega) hs).resolve_left (not_lt.mpr hsize)
  have hle := pow_le_pow_left₀ hp ht 2
  linarith only [hh,hle]

end ArcWindow
end Orchard

#print axioms Orchard.ArcBudget.two_classes
#print axioms Orchard.ArcWindow.price_limit
#print axioms Orchard.ArcWindow.remote_quota
#print axioms Orchard.ArcWindow.midpoint_test
