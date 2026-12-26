import research.translation.AxisSync
import Orchard.RunReverse
import Mathlib.Tactic.Choose
/-! Phase 8.6 §8.2. Intrinsic transverse orientations are read from
actual regular columns. No line support is needed for this part. -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section

abbrev Within (h : ℕ) (i : ℤ) := -(h:ℤ) ≤ i ∧ i ≤ h

/-- A retained run with the marked anchor at position j+1. -/
structure Arm (S : Finset Point) (p q : Point) (h : ℕ) where
  d : Run
  j : ℕ
  inside : Interior S p q d j
  left : h ≤ j+1
  right : j+1+h < d.m

variable {S : Finset Point} {p q : Point} {h : ℕ}

namespace Arm
variable (D : Arm S p q h)

def idx (i : ℤ) := ((D.j:ℤ)+1+i).toNat
def Q (i : ℤ) := D.d.q (D.idx i)
def R (i : ℤ) := D.d.r (D.idx i)

theorem bound {i : ℤ} (hi : Within h i) : D.idx i < D.d.m := by
  have := D.right
  unfold idx
  omega

theorem successor {i : ℤ} (hi : Within h i) : D.idx (i+1) = D.idx i + 1 := by
  have := D.left
  unfold idx
  omega

theorem pivot : D.Q 0 = q := by
  rw [Q,show D.idx 0 = D.j+1 by unfold idx; omega]
  exact D.inside.partner

theorem reg {i : ℤ} (hi : Within h i) : Regular S p (D.Q i) (D.R i) :=
  D.inside.valid.central _ (D.bound hi)

theorem distinct {i k : ℤ} (hi : Within h i) (hk : Within h k) (ne : i ≠ k) :
    D.Q i ≠ D.Q k := by
  apply D.inside.valid.q_ne (D.bound hi) (D.bound hk)
  have := D.left
  unfold idx
  omega

theorem other_distinct {i k : ℤ} (hi : Within h i) (hk : Within h k) (ne : i ≠ k) :
    D.R i ≠ D.R k := by
  apply D.inside.valid.r_ne (D.bound hi) (D.bound hk)
  have := D.left
  unfold idx
  omega

theorem diagonal {i : ℤ} (hi : Within h i) (hj : Within h (i+1)) :
    Regular S D.d.u (D.Q (i+1)) (D.R i) ∧
    Regular S D.d.v (D.Q i) (D.R (i+1)) ∧
    IsBase S p (D.Q (i+1)) (D.R i) ∧ IsBase S p (D.Q i) (D.R (i+1)) := by
  have hj' := D.bound hj
  rw [D.successor hi] at hj'
  rw [Q,R,Q,R,D.successor hi]
  exact ⟨D.inside.valid.plus _ hj',(D.inside.valid.minus _ hj').swap_last,
    D.inside.traced _ hj'⟩

def reversed : Arm S p q h where
  d := D.d.rev
  j := D.d.m-3-D.j
  inside := D.inside.rev
  left := by have := D.right; have := D.inside.bound; omega
  right := by
    change _ < D.d.m
    have := D.left
    have := D.inside.bound
    omega

variable {d e : Run} {i j : ℕ}

theorem swapped (hs : Spans S) (w : Interior S p q d i) (v : Interior S q p e j) :
    (d.u = e.q j ∧ d.v = e.q (j+2)) ∨
    (d.u = e.q (j+2) ∧ d.v = e.q j) := by
  have hi := w.bound
  have hn := w.valid.r_ne (i := i) (j := i+2) (by omega) hi (by omega)
  rcases v.bases hs w.prior.swap.base with hl|hl <;>
    rcases v.bases hs w.after.swap.base with hr|hr
  · exact (hn (hl.trans hr.symm)).elim
  · left
    have h₁ := w.prior.swap
    have h₂ := w.after.swap
    rw [hl] at h₁
    rw [hr] at h₂
    exact ⟨(h₁.unique v.prior).1,(h₂.unique v.after).1⟩
  · right
    have h₁ := w.prior.swap
    have h₂ := w.after.swap
    rw [hl] at h₁
    rw [hr] at h₂
    exact ⟨(h₁.unique v.after).1,(h₂.unique v.prior).1⟩
  · exact (hn (hl.trans hr.symm)).elim

theorem orient (hs : Spans S) (w : Arm S p q h) (v : Interior S q p e j) :
    ∃ B : Arm S p q h, B.d.u = e.q j ∧ B.d.v = e.q (j+2) ∧
      B.d.partners = w.d.partners ∧ B.d.m = w.d.m := by
  rcases swapped hs w.inside v with h|h
  · exact ⟨w,h.1,h.2,rfl,rfl⟩
  · exact ⟨w.reversed,h.2,h.1,Run.partners_rev w.d,rfl⟩

theorem shifted {i : ℤ} (hl : Within h (i-1)) (hr : Within h (i+1)) :
    Interior S p (D.Q i) D.d (D.idx (i-1)) := by
  have he : D.idx i = D.idx (i-1)+1 := by
    simpa using D.successor hl
  have hi : Within h i := by unfold Within at *; omega
  have hu := D.bound hr
  rw [D.successor hi,he] at hu
  exact ⟨D.inside.valid,D.inside.traced,hu,by rw [Q,he]⟩


theorem aligned_at {H : ℕ} (seed : Arm S q p (H+1)) (hs : Spans S)
    {i : ℤ} (hi : Within H i) (w : Arm S (seed.Q i) q H) :
    ∃ B : Arm S (seed.Q i) q H, B.d.u = seed.Q (i-1) ∧
      B.d.v = seed.Q (i+1) ∧ B.d.partners = w.d.partners := by
  have hl : Within (H+1) (i-1) := by unfold Within at *; omega
  have hm : Within (H+1) i := by unfold Within at *; omega
  have hr : Within (H+1) (i+1) := by unfold Within at *; omega
  obtain ⟨B,bu,bv,be,_⟩ := orient hs w (seed.shifted hl hr)
  have he : seed.idx i = seed.idx (i-1)+1 := by simpa using seed.successor hl
  refine ⟨B,bu,?_,be⟩
  have hk : seed.Q (i+1) = seed.d.q (seed.idx (i-1)+2) := by
    unfold Q
    rw [seed.successor hm,he]
  exact bv.trans hk.symm

end Arm

#print axioms Arm.bound
#print axioms Arm.successor
#print axioms Arm.pivot
#print axioms Arm.reg
#print axioms Arm.distinct
#print axioms Arm.other_distinct
#print axioms Arm.diagonal
#print axioms Arm.reversed
#print axioms Arm.swapped
#print axioms Arm.orient
#print axioms Arm.shifted
#print axioms Arm.aligned_at
end
end OrchardAudit86.Weave
