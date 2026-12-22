import Orchard.MutualTrack

/-!
# A fourth site on a mutual triangle

The two neighbours of the pivot are its first rows, so neither
can occur as a partner. This leaves an interior site between
any two mutually linked partners of the same family.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans same)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q r x y : Point}
  {g : Point → G} {κ h : G} {d e : Run} {i j : ℕ}

def Run.hasFirst (d : Run) (q : Point) := ∃ i, i < d.m ∧ d.q i = q

namespace Track

variable (a : Track S W κ g p d h)
include a

theorem step_cases' : h = d.delta p g ∨ h = -d.delta p g := by
  rw [← a.dir,Run.heading]
  exact step_cases _

theorem not_neighbor (hq : d.hasFirst q) :
    g q ≠ g p+h ∧ g q ≠ g p-h := by
  obtain ⟨i,hi,rfl⟩ := hq
  have hs := (a.label.valid.row_separation hi).1
  have hu : g (d.q i) ≠ g p-d.delta p g := by
    rw [Run.delta,sub_sub_cancel]
    exact fun he => hs (by rw [a.label.model.inj (a.label.first hi) a.label.up he]; simp [Run.rows])
  have hv : g (d.q i) ≠ g p+d.delta p g := by
    rw [← sub_neg_eq_add,← a.label.flip_delta,Run.delta,sub_sub_cancel]
    exact fun he => hs (by rw [a.label.model.inj (a.label.first hi) a.label.down he]; simp [Run.rows])
  rcases a.step_cases' with he|he
  · rw [he]
    exact ⟨hv,hu⟩
  rw [he,sub_neg_eq_add,← sub_eq_add_neg]
  exact ⟨hu,hv⟩

theorem spacing (hi : d.q i = q) (hj : d.q j = r) (hij : i < j) (hj' : j < d.m)
    (b : Track S W κ g q e h) (hr : e.hasFirst r) : i+1 < j := by
  obtain ⟨h₁,h₂⟩ := b.not_neighbor hr
  by_contra hn
  have he : g r = g q+d.delta p g := by
    rw [← hi,← hj,show j=i+1 by omega,a.label.first_step (by omega)]
  rcases a.step_cases' with hu|hu
  · exact h₁ (by rw [hu,he])
  exact h₂ (by rw [hu,sub_neg_eq_add,he])

theorem excludes (hy : y ∈ S) (hpy : p ≠ y) (ho : orbit h (g p) = orbit h (g y))
    (hi : i < d.m) (hn : d.q i ≠ y) : y ∉ line p (d.q i) := by
  rw [(a.label.valid.central _ hi).mem_iff hy]
  rintro (rfl|rfl|rfl)
  exacts [hpy rfl,hn rfl,a.other _ hi ho]

theorem avoids (hs : Spans S) (hx : x ∈ S \ W) (hy : y ∈ S)
    (hpy : p ≠ y) (ho : orbit h (g p) = orbit h (g y))
    (hi : i ≤ j) (hj : j < d.m) (hu : d.q i ≠ y) (hv : d.q j ≠ y)
    (hn : ¬arcAt g h p (d.q i) (d.q j) y) :
    same p (d.q i) x y ↔ same p (d.q j) x y := by
  refine a.label.valid.same_path hs a.trace (mem_sdiff.mp hx).1 (a.label.outside hx)
    hy hi hj ?_
  intro k hk hk'
  refine a.excludes hy hpy ho (by omega) ?_
  intro he
  have hki : i ≠ k := fun h' => hu (h' ▸ he)
  have hkj : j ≠ k := fun h' => hv (h' ▸ he)
  exact hn (he ▸ a.passes (k := k) (by omega) (by omega) hj)

theorem steady (hs : Spans S) (hx : x ∈ S \ W) (hy : y ∈ S)
    (hpy : p ≠ y) (ho : orbit h (g p) = orbit h (g y))
    (hq : d.hasFirst q) (hr : d.hasFirst r) (hu : q ≠ y) (hv : r ≠ y)
    (hn : ¬arcAt g h p q r y) : same p q x y ↔ same p r x y := by
  obtain ⟨i,hi,rfl⟩ := hq
  obtain ⟨j,hj,rfl⟩ := hr
  rcases le_total i j with he|he
  · exact a.avoids hs hx hy hpy ho he hj hu hv hn
  exact (a.avoids hs hx hy hpy ho he hi hv hu (fun hc => hn hc.symm)).symm

end Track
end Orchard.RealRows

#print axioms Orchard.RealRows.Track.spacing
#print axioms Orchard.RealRows.Track.steady
