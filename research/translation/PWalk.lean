import research.translation.PTickets
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {d : Run} {i t : ℕ}

structure Walk (S : Finset Point) (A B C : Set Point) (p : Point) (d : Run) : Prop where
  a : A ∈ axes S
  b : B ∈ axes S
  c : C ∈ axes S
  ab : A ≠ B
  bc : B ≠ C
  pivot : p ∈ A
  off : d.u ∈ A
  valid : d.Valid S p
  traced : d.Traced S p
  cols : ∀ j, j < d.m → d.q j ∈ B ∧ d.r j ∈ C

theorem ax (h : A ∈ axes S) : IsLine A := (mem_lines.mp (mem_filter.mp h).1).1
theorem rich (h : A ∈ axes S) : 4 ≤ (pointsOn S A).card :=
  (show 4 ≤ 5 by decide).trans (mem_filter.mp h).2
theorem axis_in (h : Sync.Axis S x y z A) : A ∈ axes S :=
  mem_filter.mpr ⟨mem_lines.mpr ⟨h.line,(show 2 ≤ 5 by decide).trans h.rich⟩,h.rich⟩
theorem walk {w : Sync.View S x y z} (h : Sync.Frame S x y z A B C)
    (e : Sync.Aligned w A B C) : Walk S A B C x w.d :=
  ⟨axis_in h.1,axis_in h.2.1,axis_in h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
   h.1.center,e.1,w.valid,w.traced,e.2.2⟩

namespace Walk
variable (h : Walk S A B C p d)
include h

theorem off_src : p ∉ B := by
  have a : 0 < d.m := lt_of_lt_of_le (by decide : 0 < 5) h.valid.five
  exact (h.valid.central _ a).swap.avoids (ax h.b) (rich h.b) (h.cols _ a).1

theorem distinct : p ≠ d.u := by
  have hm := h.valid.five
  intro e
  have a := (h.valid.central 0 (by omega)).swap_last
  have b := (h.valid.plus 0 (by omega)).swap_last
  rw [← e] at b
  exact h.valid.q_ne (by omega) (by omega) (by decide : 0 ≠ 1) (a.unique b)

theorem arc (hi : i+1 < d.m) : Arc S B (d.q i) (d.q (i+1)) :=
  arc_of_base (ax h.b) h.off_src (h.cols i (by omega)).1 (h.cols _ hi).1
    (h.valid.q_ne (by omega) hi (by omega)) (h.valid.central _ (by omega))
    (h.valid.central _ hi) (h.traced i hi).2

theorem marks (hi : i+3 < d.m) (o : Normal O) (u : On O B) (v : On O C ∨ On O A) :
    paid S B (d.q i) O := by
  have f (j) (hj : j+1 < d.m) := step_rel (ax h.c) (h.cols j (by omega)).2
    (h.valid.central j (by omega)) (h.valid.plus j hj)
  have diag (R) := rel_diag (O := R) (C := C) (ax h.a) h.pivot h.off h.distinct
  have off : rel p d.u C (lift (d.q (i+1))) (lift (d.q (i+1))) ≠ 0 := by
    have reg := h.valid.central (i+1) (by omega)
    intro e
    rcases (diag _).mp e with c|a
    · exact reg.swap.swap_last.swap.avoids (ax h.c) (rich h.c)
        (h.cols _ (by omega : i+1 < d.m)).2 ((rm (ax h.c)).mp c)
    exact reg.avoids (ax h.a) (rich h.a) h.pivot ((rm (ax h.a)).mp a)
  obtain ⟨P,np,bp,cp⟩ := meet (ax h.b) (ax h.c) h.bc
  obtain ⟨Q,nq,aq,bq⟩ := meet (ax h.a) (ax h.b) h.ab
  refine ⟨d.q (i+1),d.q (i+2),d.q (i+3),rel p d.u C,
    ⟨ax h.b,⟨(h.cols _ (by omega)).1,(h.cols _ (by omega)).1,
      (h.cols _ (by omega)).1,(h.cols _ hi).1⟩,?_⟩,h.arc (by omega),h.arc (by omega),
    h.arc hi,bil _ _ _,⟨f i (by omega),f (i+1) (by omega),f (i+2) hi,off⟩,
    o,u,(diag O).mpr v,P,Q,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> apply h.valid.q_ne <;> omega
  intro R nr br he
  exact ((diag _).mp he).imp (fun cr => single (ax h.b) (ax h.c) h.bc nr np br cr bp cp)
    (fun ar => single (ax h.a) (ax h.b) h.ab nr nq ar br aq bq)

theorem reaches (hi : i < d.m) (ht : t+3 ≤ d.m) (o : Normal O) (u : On O B)
    (v : On O C ∨ On O A) : d.q i ∈ reach S t O := by
  refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨h.b,?_⟩,
    mem_pointsOn.mpr ⟨(h.valid.central _ hi).q_mem,(h.cols _ hi).1⟩⟩
  unfold marked
  rw [← card_range t]
  apply card_le_card_of_injOn d.q
  · intro j hj
    have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_pointsOn.mpr ⟨(h.valid.central _ (by omega)).q_mem,
      (h.cols _ (by omega)).1⟩,h.marks (by omega) o u v⟩
  intro j hj k hk eq
  have := mem_range.mp hj
  have := mem_range.mp hk
  exact by_contra fun ne => h.valid.q_ne (by omega) (by omega) ne eq
end Walk

end Orchard.RealRows.TheoremC.Pencil
