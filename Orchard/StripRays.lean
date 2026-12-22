import Orchard.StripStep

/-!
# Two directions from a pivot on a transverse strip

At the crossing, the old pivot occurs as a partner in the new
strip. Moving along either direction gives an arithmetic progression
that avoids the new pivot and the whole opposite progression.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q : Point}
  {κ : G} {g : Point → G} {d e : Run} {i j : ℕ}

/-- One direction from a partner labelled P, with pivot Q and mate R. -/
structure Reach (X : Finset G) (P Q R δ : G) (n : ℕ) : Prop where
  inside : ∀ t, t ≤ n → P + t • δ ∈ X
  avoids : ∀ t, t ≤ n → P + t • δ ≠ Q
  disjoint : ∀ t, t ≤ n → ∀ s, s ≤ n → P + t • δ ≠ R - s • δ

/-- A length supported at a crossing, with zero allowed for a missing strip. -/
structure Width (X : Finset G) (P Q R δ : G) (n : ℕ) : Prop where
  short : 2*n + 3 ≤ X.card
  extent : ∃ a b, Reach X P Q R δ a ∧ Reach X P Q R (-δ) b ∧ n ≤ a + b + 1

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem region_size : 2*d.m + 3 ≤ W.card := by
  have hc := card_le_card h.inside
  rwa [Run.region,card_union_of_disjoint h.valid.row_disjoint,h.valid.card,h.valid.rows_card] at hc

theorem first_ne (hi : i < d.m) : g (d.q i) ≠ g p := by
  intro he
  exact (h.valid.central i hi).pq (h.model.inj (h.first hi) h.pivot he).symm

theorem first_second_ne (hi : i < d.m) (hj : j < d.m) : g (d.q i) ≠ g (d.r j) := by
  intro he
  exact h.valid.qr_ne hi hj (h.model.inj (h.first hi) (h.second hj) he)

theorem positive (hi : i < d.m) : Reach (W.image g) (g (d.q i)) (g p) (g (d.r i))
    (d.delta p g) (d.m-1-i) := by
  constructor
  · intro t ht
    rw [← h.first_translate (i := i) (t := t) (by omega)]
    exact mem_image_of_mem _ (h.first (by omega))
  · intro t ht
    rw [← h.first_translate (i := i) (t := t) (by omega)]
    exact h.first_ne (by omega)
  · intro t ht s hs
    rw [← h.first_translate (i := i) (t := t) (by omega),
      ← h.second_translate (i := i) (t := s) (by omega)]
    exact h.first_second_ne (by omega) (by omega)

theorem negative (hi : i < d.m) : Reach (W.image g) (g (d.q i)) (g p) (g (d.r i))
    (-d.delta p g) i := by
  have hq (t : ℕ) (ht : t ≤ i) : g (d.q i) + t • (-d.delta p g) = g (d.q (i-t)) := by
    have he := h.first_translate (i := i-t) (t := t) (by omega)
    rw [Nat.sub_add_cancel ht] at he
    rw [he,smul_neg,add_neg_cancel_right]
  have hr (t : ℕ) (ht : t ≤ i) : g (d.r i) - t • (-d.delta p g) = g (d.r (i-t)) := by
    have he := h.second_translate (i := i-t) (t := t) (by omega)
    rw [Nat.sub_add_cancel ht] at he
    rw [he,smul_neg,sub_neg_eq_add,sub_add_cancel]
  constructor
  · intro t ht
    rw [hq t ht]
    exact mem_image_of_mem _ (h.first (by omega))
  · intro t ht
    rw [hq t ht]
    exact h.first_ne (by omega)
  · intro t ht s hs
    rw [hq t ht,hr s hs]
    exact h.first_second_ne (by omega) (by omega)

theorem transverse_width (hs : Spans S) (hd : Interior S p q d i)
    (he : Interior S q p e j) (hw : e.region q ⊆ W) :
    Width (W.image g) (g p) (g q) (g (d.r (i+1))) (d.delta p g) e.m := by
  have k : Labelled S W κ g q e := ⟨he.valid,h.model,hw⟩
  have hj := he.bound
  have ha := k.positive (i := j+1) (by omega)
  have hb := k.negative (i := j+1) (by omega)
  have hr := hd.regular.unique he.regular.swap
  rw [he.partner,← hr] at ha hb
  refine ⟨by rw [h.model.card_labels]; exact k.region_size,?_⟩
  rcases h.transverse_step hs hd he with hδ|hδ
  · rw [hδ] at ha hb
    exact ⟨_,_,ha,hb,by omega⟩
  rw [hδ] at ha hb
  rw [neg_neg] at hb
  exact ⟨_,_,hb,ha,by omega⟩

theorem zero_width (hi : i < d.m) :
    Width (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) 0 := by
  have hp : g p ∈ W.image g := mem_image_of_mem _ h.pivot
  have hq := (h.first_ne hi).symm
  have hr : g p ≠ g (d.r i) := (h.flip.first_ne hi).symm
  have hz (t : G) : Reach (W.image g) (g p) (g (d.q i)) (g (d.r i)) t 0 := by
    constructor
    · intro i hi
      simpa only [show i = 0 by omega,zero_smul,add_zero] using hp
    · intro i hi
      simpa only [show i = 0 by omega,zero_smul,add_zero] using hq
    · intro i hi j hj
      simpa only [show i = 0 by omega,show j = 0 by omega,zero_smul,add_zero,sub_zero] using hr
  refine ⟨?_,0,0,hz _,hz _,by omega⟩
  rw [h.model.card_labels]
  have := h.region_size
  omega

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.transverse_width
#print axioms Orchard.RealRows.Labelled.zero_width
