import Orchard.ArcOutside

/-!
# Charging omitted points and the more expensive endpoint

Every member of the selected fibre pays at least its minimum
excess. All other interior points still pay the baseline parity cost.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b x y z g : G} {A U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h


theorem inside_subset : arcInside U ψ a b ⊆ A :=
  fun _ hx => h.subset (mem_arcInside.mp hx).1

omit h [AddCommGroup G] [DecidableEq G] in
theorem fibre_inside (hx : x ∈ arcInside U ψ a b) : arcFibre U ψ x ⊆ arcInside U ψ a b := by
  intro y hy
  obtain ⟨hy,he⟩ := mem_arcFibre.mp hy
  rw [mem_arcInside,he]
  exact ⟨hy,(mem_arcInside.mp hx).2⟩

omit h [AddCommGroup G] [DecidableEq G] in
theorem fibre_disjoint (hne : ψ x ≠ ψ y) : Disjoint (arcFibre U ψ x) (arcFibre U ψ y) :=
  disjoint_left.mpr fun _ hx hy => hne ((mem_arcFibre.mp hx).2.symm.trans (mem_arcFibre.mp hy).2)

include hb

theorem endpoint_degree (hx : x = a ∨ x = b) (hy : y ∈ arcFibre U ψ x) :
    arcExcess w κ A x ≤ degree y := by
  have hm : (missingRow κ A x).card ≤ (missingRow κ A y).card := by
    rcases hx with rfl|rfl
    · exact h.first _ hy
    exact h.last _ hy
  apply le_trans _ (hb.excess_le (h.subset (mem_arcFibre.mp hy).1))
  unfold arcExcess
  omega

theorem charge :
    w.charge (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤ w.G := by
  obtain ⟨x,hx,he,hq⟩ := h.chosen
  have hh := h.initial_size hb
  have hi : w.initial (A \ arcInside U ψ a b).card ≤ ((arcFibre U ψ x).card:ℤ) := by
    rcases he with rfl | rfl
    · exact hh.1
    exact hh.2
  have hy := fibre_inside hx
  have hd : Disjoint (A \ arcInside U ψ a b) (arcFibre U ψ x) :=
    disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp hz).2 (hy hx)
  have ht := hb.two_classes sdiff_subset (hy.trans h.inside_subset) hd
    (fun _ hz => h.remote_degree hb hz)
    (v := arcPrice w κ A a b) (by
      intro z hz
      rw [hq]
      exact h.endpoint_degree hb he hz)
  have hp : 0 ≤ w.parity (arcPrice w κ A a b) - w.ep := by
    have := h.price.1
    unfold OrchardFibre.Frame.parity OrchardFibre.Frame.ep
    split <;> omega
  have hm := mul_le_mul_of_nonneg_right hi hp
  unfold OrchardFibre.Frame.charge
  linarith only [hm,ht]

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.endpoint_degree
#print axioms Orchard.ArcWindow.charge
