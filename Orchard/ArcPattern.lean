import Orchard.ArcEndpoint
import Orchard.ArcInnerDegree

/-!
# The angular reduction to the finite integer scan

The midpoint and charge estimates select two integer parameters.
The common partner argument then gives the endpoint or interior
inequality, with the true sizes of the appropriate fibres.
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

theorem inner_branch
    (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (he : ψ a < ψ c ∧ ψ c < ψ b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a)
    (hsize : (arcFibre U ψ e).card ≤ (arcFibre U ψ f).card)
    (ha : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ e).card:ℤ))
    (ht : w.common (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ c).card:ℤ)) :
    w.Interior (A \ arcInside U ψ a b).card (arcPrice w κ A a b) := by
  let I := arcInside U ψ a b
  let O := A \ I
  let X := arcFibre U ψ e
  let Y := arcFibre U ψ f
  let T := arcFibre U ψ c
  let L := I \ (X ∪ Y ∪ T)
  have p : ArcInner κ A I O X Y T L := h.inner hc he hef hsize
  refine ⟨X.card,Y.card,T.card,ha,Int.ofNat_le.mpr hsize,ht,?_,
    p.interior_test hb (fun _ hx => h.remote_degree hb hx)⟩
  have hh := p.add_card
  rw [card_union_of_disjoint p.separate,Nat.cast_add,hb.size] at hh
  change (X.card:ℤ)+Y.card+T.card+O.card ≤ w.m
  omega

theorem dichotomy (hp : ArcPencil κ A k D)
    (hs : let s := ((A \ arcInside U ψ a b).card:ℤ)
      s < w.common s (arcPrice w κ A a b)) :
    let s := ((A \ arcInside U ψ a b).card:ℤ)
    let q := arcPrice w κ A a b
    w.Endpoint s q ∨ w.Interior s q := by
  intro s q
  obtain ⟨c,hc,ha,hb',ht⟩ := h.named_sizes hb hs
  by_cases he : ψ c = ψ a ∨ ψ c = ψ b
  · exact .inl (h.endpoint hb hp hc he ha hb')
  have hlt : ψ a < ψ c ∧ ψ c < ψ b := by
    obtain ⟨hl,hr⟩ := (mem_arcInside.mp (mem_arcCommon.mp hc).1).2
    exact ⟨hl.lt_of_ne (fun hh => he (.inl hh.symm)),hr.lt_of_ne (fun hh => he (.inr hh))⟩
  right
  rcases le_total (arcFibre U ψ a).card (arcFibre U ψ b).card with hsize|hsize
  · exact h.inner_branch hb hc hlt (.inl ⟨rfl,rfl⟩) hsize ha ht
  exact h.inner_branch hb hc hlt (.inr ⟨rfl,rfl⟩) hsize hb' ht

end ArcWindow

theorem ArcBudget.pattern (hb : ArcBudget w κ A k D degree)
    (hp : ArcPencil κ A k D) (hs : HasShortArc w κ A) : w.Pattern := by
  intro hw
  obtain ⟨U,ψ,a,b,h⟩ := hb.window hw hs
  exact ⟨(A \ arcInside U ψ a b).card,arcPrice w κ A a b,Int.natCast_nonneg _,
    h.omitted hb,h.price.1,h.price.2,h.charge hb,h.dichotomy hb hp⟩

theorem ArcBudget.conflict (hb : ArcBudget w κ A k D degree)
    (hp : ArcPencil κ A k D) (hs : HasShortArc w κ A) (hw : w.valid = true) : False :=
  w.conflict hw (hb.pattern hp hs)

end Orchard

#print axioms Orchard.ArcWindow.inner_branch
#print axioms Orchard.ArcWindow.dichotomy
#print axioms Orchard.ArcBudget.pattern
#print axioms Orchard.ArcBudget.conflict
