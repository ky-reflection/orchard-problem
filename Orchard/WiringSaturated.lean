import Orchard.WiringOrbit
import Orchard.WiringOrbitRows

/-!
# Every saturated run reaches a certified terminal

The proof starts at the identity digit word. Sharpness propagates
through each tail of a schedule, so the consecutive reversals of its
actual wires always follow entries in the checked table.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open Orbit

variable {α : Type} {T : Finset α} {X Y : α → ℝ} {u v : ℕ → α} {i j q s : ℕ}
  {R : α → α → Prop}

theorem Indexed.copy (h : Indexed T R v) (he : ∀ i < T.card, v i = u i) :
    Indexed T R u := by
  refine ⟨fun i hi => he _ hi ▸ h.inside _ hi,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,e⟩ := h.onto _ ha
    exact ⟨i,hi,(he _ hi).symm.trans e⟩
  intro i hi j hj
  rw [← he _ hi,← he _ hj,h.order _ hi _ hj]

theorem Indexed.unique (h : Indexed T R u) (hv : Indexed T R v) (hi : i < T.card) :
    u i = v i := by
  have hpos {w : ℕ → α} (hw : Indexed T R w) {i : ℕ} (hi : i < T.card) :
      (T.filter fun b => R b (w i)).card = i := by
    have he : ((range T.card).filter fun j => j < i) = range i := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [← hw.relabel.filter_card (P := fun j => j < i)
      (fun _ hj => (hw.order _ (mem_range.mp hj) _ hi).symm),he,card_range]
  obtain ⟨j,hj,he⟩ := hv.onto _ (h.inside _ hi)
  have hu := hpos h hi
  rw [← he,hpos hv hj] at hu
  exact he.symm.trans (congrArg v hu)

theorem Schedule.reaches (hs : Schedule T X Y v i j q)
    (ht : T.card = 16) (hx : Twice T X) (hy : Twice T Y) (h : Indexed T (Before X Y) u)
    (hc : s < Orbit.count) (he : Tracks u v (Orbit.state rows s))
    (hq : q = 0) (hg : ascents 8 X v + 2*i = 8) :
    ∃ r < ends, Indexed T (Before Y X) (fun i => u (digit (terms r) i)) := by
  induction hs generalizing s with
  | done hv =>
    obtain ⟨r,hr,hh⟩ := he.final closed hc h hx ht hy hv
    exact ⟨r,hr,hv.copy (fun i hi => hh i (by omega))⟩
  | @pair v k i j q hm hs ih =>
    rw [ht] at hm
    have hb := hs.budget (m := 8) ht hy
    have hu := gain_pair (m := 8) hm
    have hh : ascents 8 X (fun a => v (mirror k 2 a)) = ascents 8 X v + 2 := by omega
    obtain ⟨a,ha,hstep⟩ := allowed_pair hm (by omega) hh
    have hw := all_true ((Bool.and_eq_true _ _).mp (closed.verified _ (Nat.zero_le _) hc)).1 ha
    obtain ⟨hr,he'⟩ := he.step hw h hx ht ha hstep
    exact ih hr he' (by omega) (by omega)
  | @triple v k i j q hm hs ih =>
    rw [ht] at hm
    have hb := hs.budget (m := 8) ht hy
    have hu := gain_triple (m := 8) hm
    have hh : ascents 8 X (fun a => v (mirror k 3 a)) = ascents 8 X v := by omega
    obtain ⟨a,ha,hstep⟩ := allowed_triple hm hh
    have hw := all_true ((Bool.and_eq_true _ _).mp (closed.verified _ (Nat.zero_le _) hc)).1 ha
    obtain ⟨hr,he'⟩ := he.step hw h hx ht ha hstep
    exact ih hr he' hq (by omega)

theorem saturated (ht : T.card = 16) (hx : Twice T X) (hy : Twice T Y)
    (h : Indexed T (Before X Y) u) [DecidableEq α]
    (hr : Sortable T (Before Y X) (Before X Y) 4 j) :
    ∃ r < ends, Indexed T (Before Y X) (fun i => u (digit (terms r) i)) := by
  obtain ⟨q,hs⟩ := hr.schedule (active_start T X Y) h
  have hb := hs.budget (m := 8) ht hy
  have hg := h.start (m := 8) ht hx
  have he : Tracks u u (Orbit.state rows 0) := by
    rw [closed.first]
    intro i hi
    rw [start_digits i hi]
  exact hs.reaches ht hx hy h (by decide) he (by omega) (by omega)

end Orchard.Wiring

#print axioms Orchard.Wiring.Schedule.reaches
#print axioms Orchard.Wiring.saturated
