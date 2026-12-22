import Orchard.ArcPattern
import Orchard.ArcRangePaired

/-!
# Retaining the actual number of failed completions

At a repeated endpoint the named fibres have a large compulsory
deficit. The angular labels alone force this deficit, so an upper
bound obtained from any other count on this set may be used here.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open ArcRange

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b c e f : G} {A I O X Y L U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ} {q d : ℤ}

theorem ArcEdge.failure_floor (p : ArcEdge κ A I O X Y L)
    (hb : ArcBudget w κ A k D degree) (hf : ((missingPairs κ A).card:ℤ) ≤ d)
    (ho : ∀ x ∈ O, w.c+w.z q ≤ ((missingRow κ A x).card:ℤ)) :
    w.endFail O.card q X.card Y.card ≤ d := by
  have hz := sum_le_sum (s := O) ho
  rw [sum_const,nsmul_eq_mul,← arcN_failure_sum,hb.size] at hz
  have ht : (A.card:ℤ)*w.m - arcN κ A A A ≤ d := by
    rw [← hb.size,arcN_failure_sum,← Nat.cast_sum,← card_missingPairs_eq_sum]
    exact hf
  rw [hb.size,← p.add_boxes] at ht
  have hl := arcN_bound κ L A A
  rw [hb.size] at hl
  have hc := p.add_card
  rw [hb.size] at hc
  have hm := congrArg (fun t => t*w.m) hc
  unfold OrchardFibre.Frame.endFail
  dsimp only
  rw [p.remaining hb]
  linarith only [hm,ht,hz,hl,p.repeated_success,p.opposite_success (Subset.refl Y),
    arcN_bound κ Y X X]

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
  (hf : ((missingPairs κ A).card:ℤ) ≤ d)
include h hb hf

theorem bounded_edge (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a) (he : ψ c = ψ e)
    (ha : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ e).card:ℤ))
    (hb' : w.size (A \ arcInside U ψ a b).card (arcPrice w κ A a b) ≤
      ((arcFibre U ψ f).card:ℤ)) :
    boundedEnd w d (A \ arcInside U ψ a b).card (arcPrice w κ A a b) := by
  let I := arcInside U ψ a b
  let O := A \ I
  let X := arcFibre U ψ e
  let Y := arcFibre U ψ f
  let L := I \ (X ∪ Y)
  have p : ArcEdge κ A I O X Y L := h.edge hc hef he
  have ht : f ∈ U ∧ (f=a ∨ f=b) := by
    rcases hef with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h.pivots h.right,.inr rfl⟩
    exact ⟨h.pivots h.left,.inl rfl⟩
  have hu : ((missingRow κ A f).card:ℤ) ≤ w.c+arcPrice w κ A a b := by
    unfold arcPrice arcExcess
    rcases ht.2 with rfl|rfl <;> omega
  refine ⟨X.card,Y.card,ha,hb',?_,p.opposite_size hb (mem_arcFibre.mpr ⟨ht.1,rfl⟩) hu,
    p.failure_floor hb hf (fun _ hx => h.remote_loss hb hx)⟩
  have := p.remaining hb
  change (X.card:ℤ)+Y.card+O.card ≤ w.m
  omega

theorem priced : boundedPattern w d := by
  refine ⟨(A \ arcInside U ψ a b).card,arcPrice w κ A a b,Int.natCast_nonneg _,
    h.omitted hb,h.price.1,h.price.2,h.charge hb,?_⟩
  intro hs
  obtain ⟨c,hc,ha,hb',ht⟩ := h.named_sizes hb hs
  by_cases he : ψ c = ψ a ∨ ψ c = ψ b
  · rcases he with he|he
    · exact .inl (h.bounded_edge hb hf hc (.inl ⟨rfl,rfl⟩) he ha hb')
    exact .inl (h.bounded_edge hb hf hc (.inr ⟨rfl,rfl⟩) he hb' ha)
  have hlt : ψ a < ψ c ∧ ψ c < ψ b := by
    obtain ⟨hl,hr⟩ := (mem_arcInside.mp (mem_arcCommon.mp hc).1).2
    exact ⟨hl.lt_of_ne (fun hh => he (.inl hh.symm)),hr.lt_of_ne (fun hh => he (.inr hh))⟩
  right
  rcases le_total (arcFibre U ψ a).card (arcFibre U ψ b).card with hsize|hsize
  · exact h.inner_branch hb hc hlt (.inl ⟨rfl,rfl⟩) hsize ha ht
  exact h.inner_branch hb hc hlt (.inr ⟨rfl,rfl⟩) hsize hb' ht

end ArcWindow
end Orchard

#print axioms Orchard.ArcEdge.failure_floor
#print axioms Orchard.ArcWindow.bounded_edge
#print axioms Orchard.ArcWindow.priced
