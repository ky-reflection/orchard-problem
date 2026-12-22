import Orchard.EndWidth

/-!
# Both strings and the neighbouring rows of a reciprocal strip

On a nonzero return the positive and negative extents are each at
least two. Besides its forward string, each extent carries a string
through the mate of the old pivot, and both avoid the row points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {S W : Finset Point} {p : Point} {κ : G} {g : Point → G}
  {d : Run} {i j n a b : ℕ}

structure ArcRay (X : Finset G) (P Q R δ : G) (n : ℕ) : Prop extends Reach X P Q R δ n where
  two : 2 ≤ n
  next : Q + δ ∈ X
  early : ∀ t, t ≤ n → P + t • δ ≠ Q - δ
  back : ∀ t, t ≤ n → R - t • δ ∈ X
  late : ∀ t, t ≤ n → R - t • δ ≠ Q + δ

def ArcWidth (X : Finset G) (P Q R δ : G) (n : ℕ) : Prop :=
  n ≠ 0 → ∃ a b, ArcRay X P Q R δ a ∧ ArcRay X P Q R (-δ) b ∧ n ≤ a+b+1

theorem ArcRay.before_row (h : ArcRay X P Q R δ n) (he : P + a • δ = Q) :
    n + 1 < a := by
  have := h.before he
  by_contra! hn
  apply h.early n le_rfl
  rw [← he,show a=n+1 by omega,succ_nsmul,← add_assoc,add_sub_cancel_right]

theorem ArcWidth.neg (h : ArcWidth X P Q R δ n) : ArcWidth X P Q R (-δ) n := by
  intro hn
  obtain ⟨a,b,ha,hb,he⟩ := h hn
  rw [neg_neg]
  exact ⟨b,a,hb,ha,by omega⟩

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem row_down : g p + d.delta p g = g d.v := by
  have he := h.flip_delta
  change g p - g d.v = -d.delta p g at he
  rw [← sub_neg_eq_add,← he]
  abel

theorem outside_rows (hi : i < d.m) :
    g (d.q i) ≠ g p - d.delta p g ∧ g (d.r i) ≠ g p + d.delta p g := by
  rw [h.row_down,Run.delta,sub_sub_cancel]
  refine ⟨fun he => (h.valid.row_separation hi).1 ?_,fun he => (h.valid.row_separation hi).2 ?_⟩
  · rw [h.model.inj (h.first hi) h.up he]
    simp [Run.rows]
  rw [h.model.inj (h.second hi) h.down he]
  simp [Run.rows]

theorem forward_ray (hi : i+2 < d.m) :
    ArcRay (W.image g) (g (d.q i)) (g p) (g (d.r i)) (d.delta p g) (d.m-1-i) := by
  refine ⟨h.positive (by omega),by omega,?_,?_,?_,?_⟩
  · rw [h.row_down]
    exact mem_image_of_mem _ h.down
  · intro t ht
    rw [← h.first_translate (i := i) (t := t) (by omega)]
    exact (h.outside_rows (by omega)).1
  · intro t ht
    rw [← h.second_translate (i := i) (t := t) (by omega)]
    exact mem_image_of_mem _ (h.second (by omega))
  intro t ht
  rw [← h.second_translate (i := i) (t := t) (by omega)]
  exact (h.outside_rows (by omega)).2

theorem backward_ray (hi : i < d.m) (h₂ : 2 ≤ i) :
    ArcRay (W.image g) (g (d.q i)) (g p) (g (d.r i)) (-d.delta p g) i := by
  have hq (t : ℕ) (ht : t ≤ i) : g (d.q i) + t • (-d.delta p g) = g (d.q (i-t)) := by
    have he := h.first_translate (i := i-t) (t := t) (by omega)
    rw [Nat.sub_add_cancel ht] at he
    rw [he,smul_neg,add_neg_cancel_right]
  have hr (t : ℕ) (ht : t ≤ i) : g (d.r i) - t • (-d.delta p g) = g (d.r (i-t)) := by
    have he := h.second_translate (i := i-t) (t := t) (by omega)
    rw [Nat.sub_add_cancel ht] at he
    rw [he,smul_neg,sub_neg_eq_add,sub_add_cancel]
  refine ⟨h.negative hi,h₂,?_,?_,?_,?_⟩
  · rw [← h.flip_delta,h.flip.row_down]
    exact mem_image_of_mem _ h.up
  · intro t ht
    rw [hq t ht,sub_neg_eq_add,h.row_down]
    intro he
    exact (h.valid.row_separation (i := i-t) (by omega)).1
      (by rw [h.model.inj (h.first (by omega)) h.down he]; simp [Run.rows])
  · intro t ht
    rw [hr t ht]
    exact mem_image_of_mem _ (h.second (by omega))
  intro t ht
  rw [hr t ht,← sub_eq_add_neg,Run.delta,sub_sub_cancel]
  intro he
  exact (h.valid.row_separation (i := i-t) (by omega)).2
    (by rw [h.model.inj (h.second (by omega)) h.up he]; simp [Run.rows])

theorem arc_width (hs : Spans S) (ht : d.Traced S p) (hi : i < d.m)
    (he : n ≠ 0 → ∃ e j, Interior S (d.q i) p e j ∧ 0 < j ∧ j+3 < e.m ∧
      e.region (d.q i) ⊆ W ∧ n ≤ e.m) :
    ArcWidth (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) n := by
  intro hn
  obtain ⟨e,j,hj,h₀,h₁,hw,hc⟩ := he hn
  have k : Labelled S W κ g (d.q i) e := ⟨hj.valid,h.model,hw⟩
  have ha := k.forward_ray (i := j+1) h₁
  have hb := k.backward_ray (i := j+1) (by omega) (by omega)
  have hr := (h.valid.central i hi).unique hj.regular.swap
  rw [hj.partner,← hr] at ha hb
  rcases h.end_step hs ht hi hj hw with hδ|hδ
  · rw [hδ]
    exact ⟨_,_,ha,hb,by omega⟩
  rw [hδ,neg_neg]
  exact ⟨_,_,hb,ha,by omega⟩

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.arc_width
