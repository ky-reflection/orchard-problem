import research.phase86.PoleStepPhysical
import research.phase86.FiberWidth
/-! Real radius-two triangular patches on a physical GP triple.
A rotation starts at the distinguished point-axis ticket u. -/
open Orchard Finset
namespace OrchardAudit86.GP.Local
open PoleStep
open scoped Classical
noncomputable section

variable {A : Type}
def TrueAt (s : Sweep.Lines A) (X : Point) (a b c : A) : Prop :=
  s.hits X.1 X.2 = {a,b,c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

abbrev short (i : ℤ) := -2 ≤ i ∧ i ≤ 2

structure Disk (s : Sweep.Lines A) (u : A × Point) (X Y Z : Point) where
  p : ℤ → A
  q : ℤ → A
  r : ℤ → A
  zero : p 0 = u.1
  xz : u.2 ≠ Z
  p_mem : ∀ i, short i → p i ∈ s.hits u.2.1 u.2.2
  q_mem : ∀ i, short i → q i ∈ s.hits Y.1 Y.2
  r_mem : ∀ i, short i → r i ∈ s.hits Z.1 Z.2
  p_inj : ∀ i j, short i → short j → p i = p j → i = j
  q_ne : q (-1) ≠ q 0
  q_off : ∀ i, short i → ¬onAxis (point s (q i)) u.2 ∧ ¬onAxis (point s (q i)) Z
  r_off : ∀ i, short i → ¬onAxis (point s (r i)) u.2
  middle : TrueAt s X (p 0) (q 0) (r 0)
  triple : ∀ i j, short i → short j → short (-i-j) →
    ∃ t, TrueAt s t (p i) (q j) (r (-i-j))
  adjacent : ∀ i, -2 ≤ i → i < 2 →
    Neighbors (s.allAngles (q 0)) (s.angle (q 0) (p i)) (s.angle (q 0) (p (i+1)))

variable {s : Sweep.Lines A} {u : A × Point} {X Y Z : Point}

namespace TrueAt
variable {a b c : A} (h : TrueAt s X a b c)
include h

theorem mem : a ∈ s.hits X.1 X.2 ∧ b ∈ s.hits X.1 X.2 ∧ c ∈ s.hits X.1 X.2 := by
  rw [h.1]
  simp

theorem card : (s.hits X.1 X.2).card = 3 := by
  rw [h.1]
  simp [h.2.1,h.2.2.1,h.2.2.2]

theorem through : point s c ∈ line (point s a) (point s b) := by
  obtain ⟨ha,hb,hc⟩ := h.mem
  have e₁ := (mem_filter.mp ha).2
  have e₂ := (mem_filter.mp hb).2
  have e₃ := (mem_filter.mp hc).2
  unfold Sweep.Lines.y at e₁ e₂ e₃
  simp only [point,mem_line,Collinear]
  rw [show s.b c = X.2 - s.m c * X.1 by linarith only [e₃],
      show s.b b = X.2 - s.m b * X.1 by linarith only [e₂],
      show s.b a = X.2 - s.m a * X.1 by linarith only [e₁]]
  ring

theorem read_angle : s.angle b a = X.1 :=
  (s.through h.mem.2.1 (mem_erase.mpr ⟨h.2.1,h.mem.1⟩)).2.2

end TrueAt

namespace Disk
variable (D : Disk s u X Y Z)

theorem p_actual (i : ℤ) (hi : short i) :
    atX u.2 (s.m (D.p i)) = point s (D.p i) := by
  have h := (mem_filter.mp (D.p_mem i hi)).2
  unfold Sweep.Lines.y at h
  exact Prod.ext rfl (by simp only [atX,point]; linarith)

theorem q0 : D.q 0 ∈ s.labels := (mem_filter.mp (D.q_mem 0 (by decide))).1

theorem time_inj (i j : ℤ) (hi : short i) (hj : short j) (hne : i ≠ j) :
    time s (D.q 0) (D.p i) ≠ time s (D.q 0) (D.p j) := by
  intro e
  obtain ⟨a,ha⟩ := D.triple i 0 hi (by decide) (by unfold short at *; omega)
  obtain ⟨b,hb⟩ := D.triple j 0 hj (by decide) (by unfold short at *; omega)
  have t : a.1 = b.1 := ha.read_angle.symm.trans (e.trans hb.read_angle)
  have e₁ := (mem_filter.mp ha.mem.2.1).2
  have e₂ := (mem_filter.mp hb.mem.2.1).2
  rw [t] at e₁
  have v : a = b := Prod.ext t (e₁.symm.trans e₂)
  have hp := ha.mem.1
  rw [v,hb.1] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with e|e|e
  · exact hne (D.p_inj i j hi hj e)
  · exact ha.2.1 e
  · have h := (mem_filter.mp (D.p_mem i hi)).2
    rw [e] at h
    exact D.r_off _ (by unfold short at *; omega) h

def five : Quintet s u where
  p := D.q 0
  hp := D.q0
  off := (D.q_off _ (by decide)).1
  l₂ := D.p (-2)
  l := D.p (-1)
  r := D.p 1
  r₂ := D.p 2
  m₁ := D.p_mem _ (by decide)
  m₂ := D.p_mem _ (by decide)
  m₃ := D.zero ▸ D.p_mem 0 (by decide)
  m₄ := D.p_mem _ (by decide)
  m₅ := D.p_mem _ (by decide)
  e₁ := D.adjacent (-2) (by decide) (by decide)
  e₂ := by rw [← D.zero]; exact D.adjacent (-1) (by decide) (by decide)
  e₃ := by rw [← D.zero]; exact D.adjacent 0 (by decide) (by decide)
  e₄ := D.adjacent 1 (by decide) (by decide)
  n₁ := by rw [← D.zero]; exact D.time_inj _ _ (by decide) (by decide) (by decide)
  n₂ := D.time_inj _ _ (by decide) (by decide) (by decide)
  n₃ := by rw [← D.zero]; exact D.time_inj _ _ (by decide) (by decide) (by decide)

variable {P Q : Point}

def pair (hp : onAxis P u.2 ∧ onAxis P Y) (hq : onAxis Q u.2 ∧ onAxis Q Z) :
    Pair u.2 Y Z P Q where
  C := point s (D.q 0)
  D := point s (D.q (-1))
  ne := by
    intro he
    exact D.q_ne (s.separate _ (mem_filter.mp (D.q_mem _ (by decide))).1 _ D.q0
      (congrArg Prod.fst he) (congrArg Prod.snd he))
  cy := (mem_filter.mp (D.q_mem _ (by decide))).2
  dy := (mem_filter.mp (D.q_mem _ (by decide))).2
  cx := (D.q_off _ (by decide)).1
  dx := (D.q_off _ (by decide)).1
  cz := (D.q_off _ (by decide)).2
  dz := (D.q_off _ (by decide)).2
  xz := D.xz
  px := hp.1
  py := hp.2
  qx := hq.1
  qz := hq.2

theorem step_route (hp : onAxis P u.2 ∧ onAxis P Y) (hq : onAxis Q u.2 ∧ onAxis Q Z)
    (i : ℤ) (l : -2 ≤ i) (r : i < 2) :
    route s (D.pair hp hq) (s.m (D.p i)) (s.m (D.p (i+1))) := by
  have hi : short i := by unfold short; omega
  have hj : short (i+1) := by unfold short; omega
  have hk : short (-i) := by unfold short; omega
  obtain ⟨_,a⟩ := D.triple i 0 hi (by decide) (by simpa using hk)
  obtain ⟨_,b⟩ := D.triple (i+1) (-1) hj (by decide) (by unfold short; omega)
  rw [sub_zero] at a
  rw [show -(i+1)- -1 = -i by ring] at b
  obtain ⟨hm,he⟩ := mem_filter.mp (D.r_mem _ hk)
  refine ⟨_,hm,he,D.r_off _ hk,?_,?_⟩
  · rw [D.p_actual i hi]
    exact a.through
  · rw [D.p_actual _ hj]
    exact b.through

include D in
theorem mark (hp : onAxis P u.2 ∧ onAxis P Y) (hq : onAxis Q u.2 ∧ onAxis Q Z)
    (hne : P ≠ Q) : Mark s u P Q := by
  refine ⟨hne,Y,Z,D.pair hp hq,D.five,⟨_,D.q0,rfl⟩,
    ⟨_,(mem_filter.mp (D.q_mem (-1) (by decide))).1,rfl⟩,?_,?_,?_,?_⟩
  · exact D.step_route hp hq (-2) (by decide) (by decide)
  · change route s (D.pair hp hq) (s.m (D.p (-1))) (s.m u.1)
    rw [← D.zero]
    exact D.step_route hp hq (-1) (by decide) (by decide)
  · change route s (D.pair hp hq) (s.m u.1) (s.m (D.p 1))
    rw [← D.zero]
    exact D.step_route hp hq 0 (by decide) (by decide)
  · exact D.step_route hp hq 1 (by decide) (by decide)
end Disk

#print axioms TrueAt.mem
#print axioms TrueAt.card
#print axioms TrueAt.through
#print axioms TrueAt.read_angle
#print axioms Disk.p_actual
#print axioms Disk.q0
#print axioms Disk.time_inj
#print axioms Disk.five
#print axioms Disk.pair
#print axioms Disk.step_route
#print axioms Disk.mark
end
end OrchardAudit86.GP.Local
