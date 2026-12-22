import Orchard.StripExtent
import Mathlib.Order.Interval.Finset.Nat

/-!
# Summing the complementary-column estimate

A score may omit any crossing. At every retained crossing the
score may use either orientation of the reciprocal strip, and
it may be smaller than the length of that strip.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q : Point}
  {κ : G} {g : Point → G} {d : Run} {i : ℕ}

def ReturnAt (S W : Finset Point) (p q : Point) (d : Run) (n : ℕ) : Prop :=
  n ≠ 0 → (∃ i, Interior S p q d i ∨ Interior S p q d.flip i) ∧
    ∃ e j, Interior S q p e j ∧ e.region q ⊆ W ∧ n ≤ e.m

theorem ReturnAt.flip {n : ℕ} (h : ReturnAt S W p q d n) : ReturnAt S W p q d.flip n := by
  intro hn
  obtain ⟨⟨i,hi⟩,he⟩ := h hn
  rw [Run.flip_flip]
  exact ⟨⟨i,hi.symm⟩,he⟩

theorem Run.Valid.sum_partners (h : d.Valid S p) (f : Point → ℕ) :
    ∑ x ∈ d.partners, f x = ∑ i ∈ range d.m, (f (d.q i) + f (d.r i)) := by
  have hi : Set.InjOn d.q ↑(range d.m) := by
    intro i hi j hj he
    exact by_contra fun hn => h.q_ne (mem_range.mp hi) (mem_range.mp hj) hn he
  have hj : Set.InjOn d.r ↑(range d.m) := by
    intro i hi j hj he
    exact by_contra fun hn => h.r_ne (mem_range.mp hi) (mem_range.mp hj) hn he
  have hd : Disjoint ((range d.m).image d.q) ((range d.m).image d.r) := by
    apply disjoint_left.mpr
    intro t hq hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,he⟩ := mem_image.mp hr
    exact h.qr_ne (mem_range.mp hi) (mem_range.mp hj) he.symm
  rw [Run.partners,sum_union hd,sum_image hi,sum_image hj,sum_add_distrib]

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem return_width (hs : Spans S) (hi : i < d.m) {n : ℕ} (he : ReturnAt S W p (d.q i) d n) :
    Width (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) n := by
  by_cases hn : n = 0
  · subst n
    exact h.zero_width hi
  obtain ⟨⟨j,hj⟩,e,k,hk,hw,hc⟩ := he hn
  rcases hj with hd|hd
  · have hh := hd.bound
    have heq : i = j+1 := by_contra fun hne => h.valid.q_ne hi (by omega) hne hd.partner.symm
    have hu := h.transverse_width hs hd hk hw
    rw [← heq] at hu
    obtain ⟨ha,a,b,ha',hb',hl⟩ := hu
    exact ⟨by omega,a,b,ha',hb',by omega⟩
  have hh : j+2 < d.m := hd.bound
  exact (h.valid.qr_ne hi (j := j+1) (by omega) hd.partner.symm).elim

theorem return_width_right (hs : Spans S) (hi : i < d.m) {n : ℕ}
    (he : ReturnAt S W p (d.r i) d n) :
    Width (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) n := by
  have ht := h.flip.return_width hs hi he.flip
  rw [h.flip_delta,show d.flip.q = d.r from rfl,show d.flip.r = d.q from rfl] at ht
  obtain ⟨ha,a,b,h₁,h₂,hh⟩ := ht
  rw [neg_neg] at h₂
  exact ⟨ha,b,a,h₂,h₁,by omega⟩

theorem sum_centered (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x)) (t : ℕ) :
    2 * (∑ i ∈ Ico t (d.m-t), (f (d.q i) + f (d.r i))) + (d.m-2*t)*(3*d.m+2) ≤
      (d.m-2*t)*(3*W.card) := by
  let w := fun i => f (d.q i) + f (d.r i)
  have hrev : ∑ i ∈ Ico t (d.m-t), w (d.m-1-i) = ∑ i ∈ Ico t (d.m-t), w i := by
    apply sum_bij' (fun i _ => d.m-1-i) (fun i _ => d.m-1-i)
    all_goals intro i hi; rw [mem_Ico] at hi
    · rw [mem_Ico]; omega
    · rw [mem_Ico]; omega
    · omega
    · omega
  have hb (i : ℕ) (hi : i ∈ Ico t (d.m-t)) :
      w i + w (d.m-1-i) + (3*d.m+2) ≤ 3*W.card := by
    rw [mem_Ico] at hi
    have hq (j : ℕ) (hj : j < d.m) :=
      h.return_width hs hj (he _ (Run.q_mem hj))
    have hr (j : ℕ) (hj : j < d.m) :=
      h.return_width_right hs hj (he _ (Run.r_mem hj))
    have hu := h.four_widths (i := i) (j := d.m-1-i) (by omega)
      (hq i (by omega)) (hr i (by omega)) (hq _ (by omega)) (hr _ (by omega))
    unfold w
    omega
  have hu := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,hrev,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    Nat.card_Ico,show d.m-t-t=d.m-2*t by omega] at hu
  unfold w at hu
  omega

theorem sum_transverse (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x)) :
    2 * (∑ x ∈ d.partners, f x) + d.m*(3*d.m+2) ≤ d.m*(3*W.card) := by
  have hu := h.sum_centered hs f he 0
  rw [Nat.sub_zero,Nat.Ico_zero_eq_range] at hu
  rw [h.valid.sum_partners f]
  exact hu

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.return_width
#print axioms Orchard.RealRows.Labelled.sum_centered
#print axioms Orchard.RealRows.Labelled.sum_transverse
