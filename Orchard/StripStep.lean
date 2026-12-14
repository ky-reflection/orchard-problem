import Orchard.CrossTen
import Orchard.GroupModel
import Mathlib.Tactic.Abel

/-!
# The common group increment at a transverse crossing

The two strings of partners progress in opposite directions in the
group of the smooth cubic. For two traced strips crossing at interior
columns the geometric tip determines the increment up to sign.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q r : Point}
  {κ : G} {g : Point → G} {d e : Run} {i j : ℕ}

def Run.delta (d : Run) (p : Point) (g : Point → G) : G := g p - g d.u

structure Labelled (S W : Finset Point) (κ : G) (g : Point → G) (p : Point) (d : Run) :
    Prop where
  valid : d.Valid S p
  model : GroupModel W κ g
  inside : d.region p ⊆ W

theorem Regular.sum (h : Regular S p q r) (hm : GroupModel W κ g)
    (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) : g p + g q + g r = κ := by
  have he := (hm.rule hp hq hr h.pq h.pr.symm h.qr.symm).mp h.col
  rw [← he]
  abel

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem flip : Labelled S W κ g p d.flip := by
  refine ⟨h.valid.flip,h.model,?_⟩
  rw [Run.region,Run.partners_flip]
  simpa only [Run.region,Run.rows,Run.flip,pair_comm d.v d.u] using h.inside

theorem pivot : p ∈ W := h.inside (mem_union_right _ (by simp [Run.rows]))

theorem up : d.u ∈ W := h.inside (mem_union_right _ (by simp [Run.rows]))

theorem down : d.v ∈ W := h.inside (mem_union_right _ (by simp [Run.rows]))

theorem first (hi : i < d.m) : d.q i ∈ W := h.inside (mem_union_left _ (Run.q_mem hi))

theorem second (hi : i < d.m) : d.r i ∈ W := h.inside (mem_union_left _ (Run.r_mem hi))

theorem first_step (hi : i+1 < d.m) : g (d.q (i+1)) = g (d.q i) + d.delta p g := by
  have h₀ := (h.valid.central i (by omega)).sum h.model h.pivot (h.first (by omega))
    (h.second (by omega))
  have h₁ := (h.valid.plus i hi).sum h.model h.up (h.first hi) (h.second (by omega))
  have he := add_right_cancel (h₁.trans h₀.symm)
  apply add_left_cancel (a := g d.u)
  rw [he,Run.delta]
  abel

theorem second_step (hi : i+1 < d.m) : g (d.r (i+1)) = g (d.r i) - d.delta p g := by
  have h₀ := (h.valid.central i (by omega)).sum h.model h.pivot (h.first (by omega))
    (h.second (by omega))
  have h₁ := (h.valid.central (i+1) hi).sum h.model h.pivot (h.first hi) (h.second hi)
  apply add_left_cancel (a := g p + g (d.q (i+1)))
  rw [h₁,← h₀,h.first_step hi]
  abel

theorem flip_delta : d.flip.delta p g = -d.delta p g := by
  have hi := h.valid.five
  have he : g (d.r 1) = g (d.r 0) + d.flip.delta p g := h.flip.first_step (i := 0) (by
    change 1 < d.m
    omega)
  have he' := h.second_step (i := 0) (by omega)
  rw [sub_eq_add_neg] at he'
  exact add_left_cancel (he.symm.trans he')

theorem first_translate {t : ℕ} (hi : i+t < d.m) :
    g (d.q (i+t)) = g (d.q i) + t • d.delta p g := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,h.first_step (i := i+t) hi,ih (by omega),succ_nsmul,add_assoc]

theorem second_translate {t : ℕ} (hi : i+t < d.m) :
    g (d.r (i+t)) = g (d.r i) - t • d.delta p g := by
  have he := h.flip.first_translate hi
  rw [h.flip_delta,smul_neg,← sub_eq_add_neg] at he
  exact he

theorem translate_inj (hi : i < d.m) (hj : j < d.m)
    (he : i • d.delta p g = j • d.delta p g) : i = j := by
  have hi' := h.first_translate (i := 0) (t := i) (by omega)
  have hj' := h.first_translate (i := 0) (t := j) (by omega)
  rw [zero_add,he] at hi'
  rw [zero_add] at hj'
  have he' := h.model.inj (h.first hi) (h.first hj) (hi'.trans hj'.symm)
  exact by_contra fun hne => h.valid.q_ne hi hj hne he'

theorem transverse_step (hs : Spans S) (hd : Interior S p q d i)
    (he : Interior S q p e j) : e.delta q g = d.delta p g ∨ e.delta q g = -d.delta p g := by
  have hi := hd.bound
  have ht := he.prior.swap
  rcases hd.bases hs ht.base with hz|hz
  · rw [hz] at ht
    have hu := (ht.unique hd.prior).1
    left
    rw [Run.delta,hu,← hd.partner,h.first_step (by omega)]
    abel
  rw [hz] at ht
  have hu := (ht.unique hd.after).1
  right
  rw [Run.delta,hu,← hd.partner,h.first_step (i := i+1) hi]
  abel

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.first_translate
#print axioms Orchard.RealRows.Labelled.second_translate
#print axioms Orchard.RealRows.Labelled.transverse_step
