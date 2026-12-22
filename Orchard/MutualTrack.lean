import Orchard.MutualArc
import Orchard.MutualBound
import Orchard.MutualPath

/-!
# A strip with one family on the pivot cycle

Orient a strip so that the first column family lies in the pivot
orbit and the second lies in a different orbit. Lifting the first
family away from the pivot gives consecutive integer positions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q r x : Point}
  {g : Point → G} {κ h : G} {d : Run} {i j : ℕ}

namespace Labelled

variable (a : Labelled S W κ g p d)
include a

theorem outside (hx : x ∈ S \ W) (i : ℕ) (hi : i < d.m) : x ∉ line p (d.q i) := by
  obtain ⟨hs,hw⟩ := mem_sdiff.mp hx
  rw [(a.valid.central i hi).mem_iff hs]
  rintro (rfl|rfl|rfl)
  exacts [hw a.pivot,hw (a.first hi),hw (a.second hi)]

theorem first_orbit (he : d.heading p g = h) (hi : i < d.m) (hj : j < d.m) :
    orbit h (g (d.q i)) = orbit h (g (d.q j)) := by
  have ho (k : ℕ) (hk : k < d.m) : orbit h (g (d.q k)) = orbit h (g (d.q 0)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply Eq.trans _ (ih (by omega))
      rw [a.first_step hk]
      subst h
      rcases step_cases (d.delta p g) with ht|ht
      · rw [Run.heading,ht,orbit_step]
      rw [Run.heading,ht,← orbit_step (-d.delta p g) (g (d.q k)+d.delta p g),
        add_neg_cancel_right]
  exact (ho _ hi).trans (ho _ hj).symm

theorem second_orbit (he : d.heading p g = h) (hi : i < d.m) (hj : j < d.m) :
    orbit h (g (d.r i)) = orbit h (g (d.r j)) :=
  a.flip.first_orbit (a.flip_heading.trans he) hi hj

end Labelled

def cycleMark (g : Point → G) (h : G) (p q : Point) : ℤ :=
  turn (period h) (pos ∅ h (g p)) (pos ∅ h (g q))

def arcAt (g : Point → G) (h : G) (p q r x : Point) : Prop :=
  between (cycleMark g h p q) (cycleMark g h p r) (cycleMark g h p x)

structure Track (S W : Finset Point) (κ : G) (g : Point → G) (p : Point) (d : Run)
    (h : G) : Prop where
  label : Labelled S W κ g p d
  trace : d.Traced S p
  dir : d.heading p g = h
  per : 0 < period h
  main : ∀ i, i < d.m → orbit h (g p) = orbit h (g (d.q i))
  other : ∀ i, i < d.m → orbit h (g p) ≠ orbit h (g (d.r i))

namespace Track

variable (a : Track S W κ g p d h)
include a

theorem pos_ne (hi : i < d.m) : pos ∅ h (g p) ≠ pos ∅ h (g (d.q i)) :=
  pos_inj ∅ (a.main i hi) (fun he =>
    (a.label.valid.central _ hi).pq (a.label.model.inj a.label.pivot (a.label.first hi) he))

theorem lift_inc (he : h = d.delta p g) (hi : i+1 < d.m) :
    cycleMark g h p (d.q (i+1)) = cycleMark g h p (d.q i)+1 := by
  have he' : g (d.q (i+1)) = g (d.q i)+h := by rw [he,a.label.first_step hi]
  have hn : g p ≠ g (d.q i)+h := by
    rw [← he']
    exact fun ht => (a.label.valid.central _ hi).pq
      (a.label.model.inj a.label.pivot (a.label.first hi) ht)
  rw [cycleMark,cycleMark,he']
  exact lifted_step ∅ a.per (a.main i (by omega)) hn

theorem lift_dec (he : h = -d.delta p g) (hi : i+1 < d.m) :
    cycleMark g h p (d.q i) = cycleMark g h p (d.q (i+1))+1 := by
  have he' : g (d.q i) = g (d.q (i+1))+h := by rw [he,a.label.first_step hi,add_neg_cancel_right]
  have hn : g p ≠ g (d.q (i+1))+h := by
    rw [← he']
    exact fun ht => (a.label.valid.central i (by omega)).pq
      (a.label.model.inj a.label.pivot (a.label.first (by omega)) ht)
  rw [cycleMark,cycleMark,he']
  exact lifted_step ∅ a.per (a.main _ hi) hn

theorem lift (hi : i < d.m) :
    cycleMark g h p (d.q i) = if h = d.delta p g then cycleMark g h p (d.q 0)+i
      else cycleMark g h p (d.q 0)-i := by
  induction i with
  | zero => simp
  | succ i ih =>
    specialize ih (by omega)
    by_cases he : h = d.delta p g
    · rw [ite_eq_left he,a.lift_inc he hi,ih,ite_eq_left he]
      omega
    have ht : h = -d.delta p g := by
      have hc := step_cases (d.delta p g)
      rw [← Run.heading,a.dir] at hc
      exact hc.resolve_left he
    rw [ite_eq_right he] at ih ⊢
    have := a.lift_dec ht hi
    omega

theorem passes {k : ℕ} (hi : i < k) (hk : k < j) (hj : j < d.m) :
    arcAt g h p (d.q i) (d.q j) (d.q k) := by
  rw [arcAt,a.lift (i := i) (by omega),a.lift hj,a.lift (i := k) (by omega)]
  unfold between
  split_ifs <;> omega

end Track
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.first_orbit
#print axioms Orchard.RealRows.Track.passes
