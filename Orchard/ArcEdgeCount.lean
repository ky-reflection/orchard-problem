import Orchard.ArcEdge
import Orchard.ArcCompanion

/-!
# Endpoint failure and degree inequalities

The failure count gains three copies of the loss of the reflecting
family. When the numerical test requests recovery, this forces the
companion translate and its additional internal charge.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ f : G} {A I O X Y L : Finset G} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ} {q u : ℤ}

def arcExceptional (w : OrchardFibre.Frame) (s a b l u : ℤ) : Prop :=
  0 < s ∧ l=0 ∧ s ≤ b-w.c-u ∧ 9*(a*a+b*b+s*s-a*b-a*s-b*s) < w.r*w.r

namespace ArcEdge

variable (p : ArcEdge κ A I O X Y L) (hb : ArcBudget w κ A k D degree)
include p hb

theorem remaining : w.m-O.card-X.card-Y.card = (L.card:ℤ) := by
  have := p.add_card
  have := hb.size
  omega

theorem opposite_size (hf : f ∈ Y) (hu : ((missingRow κ A f).card:ℤ) ≤ w.c+u) :
    w.m-w.c-u-2*O.card ≤ (X.card:ℤ) := by
  have h₁ := p.opposite_success (singleton_subset_iff.mpr hf)
  have h₂ := arcN_bound κ {f} X X
  rw [card_singleton,Nat.cast_one,mul_one] at h₁
  rw [card_singleton,Nat.cast_one,one_mul] at h₂
  have h₃ := arcN_missing κ f A
  rw [hb.size] at h₃
  omega

theorem failures (ho : ∀ x ∈ O, w.c+w.z q ≤ ((missingRow κ A x).card:ℤ)) :
    w.endFail O.card q X.card Y.card + 3*((X.card:ℤ)*Y.card-arcN κ Y X X) ≤ w.D := by
  have hz := sum_le_sum (s := O) ho
  rw [sum_const,nsmul_eq_mul,← arcN_failure_sum,hb.size] at hz
  have ht := hb.box_total
  rw [hb.size,← p.add_boxes] at ht
  have hl := arcN_bound κ L A A
  rw [hb.size] at hl
  have hc := p.add_card
  rw [hb.size] at hc
  have hm := congrArg (fun t => t*w.m) hc
  unfold OrchardFibre.Frame.endFail
  dsimp only
  rw [p.remaining hb]
  linarith only [hm,ht,hz,hl,p.repeated_success,p.opposite_success (Subset.refl Y)]

theorem failure_test (ho : ∀ x ∈ O, w.c+w.z q ≤ ((missingRow κ A x).card:ℤ)) :
    w.endFail O.card q X.card Y.card ≤ w.D := by
  have hh := arcN_bound κ Y X X
  linarith only [p.failures hb ho,hh]

theorem recover (hp : ArcPencil κ A k D) (hne : X.Nonempty)
    (ho : ∀ x ∈ O, w.c+w.z q ≤ ((missingRow κ A x).card:ℤ))
    (hs : (X.card:ℤ) < 2*Y.card)
    (hh : w.D < w.endFail O.card q X.card Y.card + 3*((Y.card:ℤ)-1)) :
    max 0 (((X.card:ℤ)-2*w.k)*(X.card-Y.card)-X.card) ≤ arcDef D X X := by
  obtain ⟨x,hx⟩ := hne
  rw [← hb.exterior]
  exact hp.companion (p.left.trans p.sub) (p.right.trans p.sub) hx p.xx
    (by linarith only [hh,p.failures hb ho]) hs

theorem cross_cost {Z : Finset G} (hz : Z ⊆ A) (hd : Disjoint X Z) {v : ℤ}
    (hs : arcN κ X Z A ≤ (Z.card:ℤ)*v) :
    (Z.card:ℤ)*max 0 ((X.card:ℤ)-v-w.k) ≤ arcDef D X Z := by
  have hh := hb.box_cost hz (p.left.trans p.sub) hd.symm
  rw [hb.arcDef_swap Z X,arcN_swap κ Z X] at hh
  rcases max_choice (0:ℤ) ((X.card:ℤ)-v-w.k) with he|he
  · rw [he,mul_zero]
    exact arcDef_nonneg _ _ _
  rw [he]
  linarith only [hs,hh]

theorem charges (hy : ∀ y ∈ Y, u ≤ degree y) :
    2*(arcDef D X O+arcDef D X L)+(Y.card:ℤ)*w.parity u+arcDef D X X ≤ w.G := by
  have hx := hb.arcDef_le (p.left.trans p.sub) (X ∪ L ∪ O)
  rw [arcDef_split _ _ (disjoint_union_left.mpr ⟨p.xout,p.lout⟩),
    arcDef_split _ _ p.xrest] at hx
  have hl := hb.arcDef_le (p.other.trans p.sub) X
  have ho := hb.arcDef_le p.outer X
  rw [hb.arcDef_swap L X] at hl
  rw [hb.arcDef_swap O X] at ho
  have hh := hb.total
  rw [← p.add_sum] at hh
  linarith only [hx,hl,ho,hh,hb.box_minimum (p.right.trans p.sub) hy]

theorem degree_test (hp : ArcPencil κ A k D) (hne : X.Nonempty)
    (ho : ∀ x ∈ O, w.c+w.z q ≤ ((missingRow κ A x).card:ℤ))
    (hy : ∀ y ∈ Y, u ≤ degree y)
    (he : arcExceptional w O.card X.card Y.card L.card u → arcN κ X O A ≤ 0) :
    w.endDegree O.card q X.card Y.card u ≤ w.G := by
  have hl := p.cross_cost hb (p.other.trans p.sub) p.xrest (v := L.card)
    ((arcN_restrict (fun _ hx _ hy _ hz hs => ⟨hx,hy,p.xl hx hy hz hs⟩)).trans
      (arcN_right κ X L L))
  have h₁ := p.charges hb hy
  unfold OrchardFibre.Frame.endDegree
  dsimp only
  rw [p.remaining hb]
  have hm : (if w.n < 80 ∧ (X.card:ℤ) < 2*Y.card ∧
      w.endFail O.card q X.card Y.card + 3*((Y.card:ℤ)-1) > w.D
      then max 0 (((X.card:ℤ)-2*w.k)*(X.card-Y.card)-X.card) else 0) ≤ arcDef D X X := by
    split
    · rename_i h
      exact p.recover hb hp hne ho h.2.1 h.2.2
    exact arcDef_nonneg _ _ _
  split
  · rename_i h
    have h₂ := p.cross_cost hb p.outer p.xout (v := 0) (by rw [mul_zero]; exact he h)
    linarith only [h₁,h₂,hl,hm]
  have h₂ := p.cross_cost hb p.outer p.xout (v := O.card)
    ((arcN_restrict (fun _ hx _ hy _ hz hs => ⟨hx,hy,p.xo hx hy hz hs⟩)).trans
      (arcN_right κ X O O))
  linarith only [h₁,h₂,hl,hm]

end ArcEdge
end Orchard

#print axioms Orchard.ArcEdge.opposite_size
#print axioms Orchard.ArcEdge.failures
#print axioms Orchard.ArcEdge.failure_test
#print axioms Orchard.ArcEdge.recover
#print axioms Orchard.ArcEdge.charges
#print axioms Orchard.ArcEdge.degree_test
