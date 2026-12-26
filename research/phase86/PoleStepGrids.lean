import research.phase86.PoleStepFans
import research.phase86.FiberGap

/-! One set of local data constructs both the pole table and the
neighboring-column witnesses used in the nonalternation argument. -/
open Orchard Finset
namespace OrchardAudit86.GP.Local
open scoped Classical
noncomputable section
variable {A : Type} {C : Type*}

/-- Ordered true column; the shortest incident support is listed first.
Each cyclic reading of the radius-two patch is taken with the predecessor
axis as the projection-center axis and the successor as the output axis. -/
structure Grids (s : Sweep.Lines A) (S : Finset C) (center : C → Point) where
  u : C → A × Point
  v : C → A × Point
  w : C → A × Point
  P : C → Point
  Q : C → Point
  R : C → Point
  inject : Set.InjOn s.m ↑s.labels
  unique : Set.InjOn center ↑S
  data : ∀ x ∈ S, TrueAt s (center x) (u x).1 (v x).1 (w x).1
  p_on : ∀ x ∈ S, onAxis (P x) (u x).2 ∧ onAxis (P x) (w x).2
  q_on : ∀ x ∈ S, onAxis (Q x) (v x).2 ∧ onAxis (Q x) (u x).2
  r_on : ∀ x ∈ S, onAxis (R x) (w x).2 ∧ onAxis (R x) (v x).2
  corners : ∀ x ∈ S, P x ≠ Q x ∧ Q x ≠ R x ∧ R x ≠ P x
  left : ∀ x ∈ S, Disk s (u x) (center x) (w x).2 (v x).2
  mid : ∀ x ∈ S, Disk s (v x) (center x) (u x).2 (w x).2
  right : ∀ x ∈ S, Disk s (w x) (center x) (v x).2 (u x).2
  small_v : ∀ x ∈ S, axisSize s id (u x) ≤ axisSize s id (v x)
  small_w : ∀ x ∈ S, axisSize s id (u x) ≤ axisSize s id (w x)

variable {s : Sweep.Lines A} {S : Finset C} {center : C → Point}

namespace Grids
variable (D : Grids s S center)

def config : Config s S center where
  u := D.u
  v := D.v
  w := D.w
  P := D.P
  Q := D.Q
  R := D.R
  inject := D.inject
  unique := D.unique
  triple := fun x hx => (D.data x hx).1
  three := fun x hx => (D.data x hx).2
  local_u := fun x hx =>
    (D.left x hx).mark (D.p_on x hx) (D.q_on x hx).symm (D.corners x hx).1
  local_v := fun x hx =>
    (D.mid x hx).mark (D.q_on x hx) (D.r_on x hx).symm (D.corners x hx).2.1
  local_w := fun x hx =>
    (D.right x hx).mark (D.r_on x hx) (D.p_on x hx).symm (D.corners x hx).2.2
  small_v := D.small_v
  small_w := D.small_w

theorem fan (x : C) (hx : x ∈ S) (t : A × Point)
    (ht : Uses D.config.table x t) : s.Fan t.1 (center x) t.2 := by
  rcases D.config.uses.mp ht with h|h|h
  · rw [h]
    exact (D.left x hx).fan_data D.inject
  · rw [h]
    exact (D.mid x hx).fan_data D.inject
  · rw [h]
    exact (D.right x hx).fan_data D.inject

theorem physical : Physical s S D.config.table center id id := D.config.physical

/-- Optional larger arm, specified by real labels rather than a cardinality
bound or a presumed lower bound on the GP charge. -/
def Long (h : ℕ) : Prop :=
  ∀ (x : C) (hx : x ∈ S),
    (∀ i ∈ range h, (D.left x hx).p i ∈ s.hits (D.u x).2.1 (D.u x).2.2) ∧
    (∀ i ∈ range h, ∀ j ∈ range h, (D.left x hx).p i = (D.left x hx).p j → i = j)

theorem length_lower {h : ℕ} (hl : D.Long h) (x : C) (hx : x ∈ S) :
    (h : ℝ) ≤ shortest s D.config.table id x := by
  have ha : (range h).card ≤ (s.hits (D.u x).2.1 (D.u x).2.2).card :=
    card_le_card_of_injOn (fun i : ℕ => (D.left x hx).p i)
      (fun i hi => (hl x hx).1 i hi) (fun i hi j hj => (hl x hx).2 i hi j hj)
  rw [card_range] at ha
  exact Nat.cast_le.mpr ha

end Grids

#print axioms Grids.config
#print axioms Grids.fan
#print axioms Grids.physical
#print axioms Grids.length_lower
end
end OrchardAudit86.GP.Local
