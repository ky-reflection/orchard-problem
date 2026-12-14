import Orchard.ArcEdgeFree

/-!
# The endpoint branch of the integer fibre scan

Orient the interval so that the repeated endpoint is listed first.
No assumption on the orientation of the original argument is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b c e f : G} {A U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h hb

theorem edge_branch (hp : ArcPencil κ A k D)
    (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a) (he : ψ c = ψ e)
    (ha : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ e).card:ℤ))
    (hb' : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ f).card:ℤ)) :
    w.Endpoint (A \ arcInside U ψ a b).card (arcPrice w κ A a b) := by
  let I := arcInside U ψ a b
  let O := A \ I
  let X := arcFibre U ψ e
  let Y := arcFibre U ψ f
  let L := I \ (X ∪ Y)
  let u := arcExcess w κ A f
  have p : ArcEdge κ A I O X Y L := h.edge hc hef he
  have ht : e ∈ U ∧ f ∈ U ∧ (f=a ∨ f=b) := by
    rcases hef with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h.pivots h.left,h.pivots h.right,.inr rfl⟩
    exact ⟨h.pivots h.right,h.pivots h.left,.inl rfl⟩
  have hu : 0 ≤ u ∧ u ≤ arcPrice w κ A a b ∧
      ((missingRow κ A f).card:ℤ) ≤ w.c+u := by
    unfold u arcPrice arcExcess
    rcases ht.2.2 with rfl|rfl <;> omega
  have ho : ∀ x ∈ O, w.c+w.z (arcPrice w κ A a b) ≤ ((missingRow κ A x).card:ℤ) :=
    fun _ hx => h.remote_loss hb hx
  refine ⟨X.card,Y.card,u,ha,hb',?_,hu.1,hu.2.1,p.opposite_size hb
    (mem_arcFibre.mpr ⟨ht.2.1,rfl⟩) hu.2.2,p.failure_test hb ho,?_⟩
  · have := p.remaining hb
    change (X.card:ℤ)+Y.card+O.card ≤ w.m
    omega
  exact p.degree_test hb hp ⟨e,mem_arcFibre.mpr ⟨ht.1,rfl⟩⟩ ho
    (fun _ hy => h.endpoint_degree hb ht.2.2 hy) (h.edge_exceptional hc hef he hu.2.2)

theorem endpoint (hp : ArcPencil κ A k D)
    (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (he : ψ c = ψ a ∨ ψ c = ψ b)
    (ha : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ a).card:ℤ))
    (hb' : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ b).card:ℤ)) :
    w.Endpoint (A \ arcInside U ψ a b).card (arcPrice w κ A a b) := by
  rcases he with he|he
  · exact h.edge_branch hb hp hc (.inl ⟨rfl,rfl⟩) he ha hb'
  exact h.edge_branch hb hp hc (.inr ⟨rfl,rfl⟩) he hb' ha

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.edge_branch
#print axioms Orchard.ArcWindow.endpoint
