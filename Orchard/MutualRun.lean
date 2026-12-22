import Orchard.MutualMove
import Orchard.StripStep

/-!
# A common colour along a labelled run

Choose an orientation once for the unordered step. The only
two-colour input needed on a run is constancy on consecutive
columns of a pair of complete cycles.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

namespace Mutual

variable {G : Type*} [AddCommGroup G] {A : Finset G} {x y z y' z' h : G}
  {aux : G → G → G → G → ℤ}

def step (h : G) := Classical.epsilon (fun u => u=h ∨ u= -h)

theorem step_cases (h : G) : step h=h ∨ step h= -h :=
  Classical.epsilon_spec (p := fun u => u=h ∨ u= -h) ⟨h,.inl rfl⟩

@[simp] theorem step_neg (h : G) : step (-h)=step h := by
  unfold step
  congr 1
  funext x
  rw [neg_neg,or_comm]

def proper (aux : G → G → G → G → ℤ) : Prop :=
  ∀ h x y z, x ≠ y → aux h x y z % 2 ≠ aux h y x z % 2

theorem forward (hy : x ≠ y') (hz : x ≠ z) (hy' : y' ∈ A) (hz' : z ∈ A)
    (he : y'=y+h) (hf : z=z'+h)
    (ha : double A h x y z → aux h x y z % 2 = aux h x y' z' % 2)
    (hb : double A h x z y → aux h x z y % 2 = aux h x z' y' % 2) :
    slot A h aux x y z = slot A h aux x y' z' := by
  subst y' z
  symm
  apply move hy hz hy' hz'
  · intro hd
    exact (ha (by unfold double; rw [orbit_step]; exact hd)).symm
  intro hd
  exact hb (by unfold double; rw [orbit_step]; exact hd)

end Mutual

namespace RealRows

open Mutual

variable {G : Type*} [AddCommGroup G]
  {S W : Finset Point} {p : Point} {g : Point → G} {κ : G}
  {d : Run} {i : ℕ} {aux : G → G → G → G → ℤ}

def Run.heading (d : Run) (p : Point) (g : Point → G) : G := step (d.delta p g)

def Run.agrees (d : Run) (W : Finset Point) (g : Point → G)
    (aux : G → G → G → G → ℤ) (p : Point) : Prop :=
  let h := d.heading p g
  ∀ i, i+1 < d.m → double (W.image g) h (g p) (g (d.q i)) (g (d.r i)) →
    aux h (g p) (g (d.q i)) (g (d.r i)) % 2 =
      aux h (g p) (g (d.q (i+1))) (g (d.r (i+1))) % 2

def Run.colour (d : Run) (W : Finset Point) (g : Point → G)
    (aux : G → G → G → G → ℤ) (p : Point) : ℤ :=
  slot (W.image g) (d.heading p g) aux (g p) (g (d.q 0)) (g (d.r 0))

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem flip_heading : d.flip.heading p g = d.heading p g := by
  rw [Run.heading,h.flip_delta,step_neg,Run.heading]

theorem flip_colour (aux : G → G → G → G → ℤ) : d.flip.colour W g aux p = d.colour W g aux p := by
  rw [Run.colour,Run.colour,h.flip_heading]
  exact slot_swap _ _ _ _ _ _

theorem colour_forward (hf : d.heading p g = d.delta p g)
    (ha : d.agrees W g aux p) (hb : d.flip.agrees W g aux p) (hi : i+1 < d.m) :
    slot (W.image g) (d.heading p g) aux (g p) (g (d.q i)) (g (d.r i)) =
      slot (W.image g) (d.heading p g) aux (g p) (g (d.q (i+1))) (g (d.r (i+1))) := by
  have he : g (d.q (i+1)) = g (d.q i)+d.heading p g := by rw [hf,h.first_step hi]
  have hu : g (d.r i) = g (d.r (i+1))+d.heading p g := by
    rw [hf,h.second_step hi,sub_add_cancel]
  have hq : g p ≠ g (d.q (i+1)) := fun hh =>
    (h.valid.central _ hi).pq (h.model.inj h.pivot (h.first hi) hh)
  have hr : g p ≠ g (d.r i) := fun hh =>
    (h.valid.central i (by omega)).pr (h.model.inj h.pivot (h.second (by omega)) hh)
  have hb' := hb i hi
  rw [h.flip_heading] at hb'
  exact forward hq hr (mem_image_of_mem _ (h.first hi))
    (mem_image_of_mem _ (h.second (by omega))) he hu (ha i hi) hb'

theorem colour_const (ha : d.agrees W g aux p) (hb : d.flip.agrees W g aux p) (hi : i < d.m) :
    d.colour W g aux p =
      slot (W.image g) (d.heading p g) aux (g p) (g (d.q i)) (g (d.r i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply (ih (by omega)).trans
    rcases step_cases (d.delta p g) with hf|hf
    · exact h.colour_forward hf ha hb hi
    have hf' : d.flip.heading p g = d.flip.delta p g := by
      rw [h.flip_heading,h.flip_delta]
      exact hf
    have hc := h.flip.colour_forward (i := i) hf' hb (by rw [Run.flip_flip]; exact ha) hi
    rw [h.flip_heading] at hc
    rw [slot_swap _ _ _ _ (g (d.q i)),slot_swap _ _ _ _ (g (d.q (i+1)))]
    exact hc

end Labelled
end RealRows
end Orchard

#print axioms Orchard.Mutual.forward
#print axioms Orchard.RealRows.Labelled.flip_colour
#print axioms Orchard.RealRows.Labelled.colour_const
