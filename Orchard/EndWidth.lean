import Orchard.CrossEnds

/-!
# Reciprocal widths at endpoints

Only one tip is needed to identify the transverse increment up to
sign. The starting point can therefore be anywhere on a traced strip.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q t b c : Point}
  {κ : G} {g : Point → G} {d e : Run} {i j n : ℕ}

def ReturnInside (S W : Finset Point) (p q : Point) (n : ℕ) : Prop :=
  n ≠ 0 → ∃ e j, Interior S q p e j ∧ e.region q ⊆ W ∧ n ≤ e.m

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem tip_step (hs : Spans S) (hd : Interior S p q d i) (ht : Tip S p q t b c) :
    g q - g b = d.delta p g ∨ g q - g b = -d.delta p g := by
  have hi := hd.bound
  rcases hd.bases hs ht.base with hz|hz
  · rw [hz] at ht
    left
    rw [(ht.unique hd.prior).1,← hd.partner,h.first_step (by omega)]
    abel
  rw [hz] at ht
  right
  rw [(ht.unique hd.after).1,← hd.partner,h.first_step (i := i+1) hi]
  abel

theorem end_step (hs : Spans S) (ht : d.Traced S p) (hi : i < d.m)
    (he : Interior S (d.q i) p e j) (hw : e.region (d.q i) ⊆ W) :
    d.delta p g = e.delta (d.q i) g ∨ d.delta p g = -e.delta (d.q i) g := by
  have k : Labelled S W κ g (d.q i) e := ⟨he.valid,h.model,hw⟩
  cases i with
  | zero =>
    have he' := k.tip_step hs he (h.valid.initial_tip ht rfl).swap
    change d.flip.delta p g = _ ∨ d.flip.delta p g = _ at he'
    rw [h.flip_delta,neg_eq_iff_eq_neg,neg_inj] at he'
    exact he'.symm
  | succ i =>
    have htip : Tip S p (d.q (i+1)) (d.r i) (d.q i) d.u :=
      ⟨(ht i hi).1,(h.valid.central i (by omega)).swap_last,
        (h.valid.plus i hi).swap.swap_last⟩
    exact k.tip_step hs he htip.swap

theorem end_width (hs : Spans S) (ht : d.Traced S p) (hi : i < d.m)
    (he : ReturnInside S W p (d.q i) n) :
    Width (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) n := by
  by_cases hn : n = 0
  · subst n
    exact h.zero_width hi
  obtain ⟨e,j,hj,hw,hc⟩ := he hn
  have k : Labelled S W κ g (d.q i) e := ⟨hj.valid,h.model,hw⟩
  have hu := hj.bound
  have ha := k.positive (i := j+1) (by omega)
  have hb := k.negative (i := j+1) (by omega)
  have hr := (h.valid.central i hi).unique hj.regular.swap
  rw [hj.partner,← hr] at ha hb
  refine ⟨by rw [h.model.card_labels]; have := k.region_size; omega,?_⟩
  rcases h.end_step hs ht hi hj hw with hδ|hδ
  · rw [hδ]
    exact ⟨_,_,ha,hb,by omega⟩
  rw [hδ,neg_neg]
  exact ⟨_,_,hb,ha,by omega⟩

theorem end_width_right (hs : Spans S) (ht : d.Traced S p) (hi : i < d.m)
    (he : ReturnInside S W p (d.r i) n) :
    Width (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) n := by
  have hw := h.flip.end_width hs ht.flip hi he
  rw [h.flip_delta,show d.flip.q = d.r from rfl,show d.flip.r = d.q from rfl] at hw
  obtain ⟨ha,a,b,h₁,h₂,hh⟩ := hw
  rw [neg_neg] at h₂
  exact ⟨ha,b,a,h₂,h₁,by omega⟩

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.end_step
#print axioms Orchard.RealRows.Labelled.end_width
#print axioms Orchard.RealRows.Labelled.end_width_right
