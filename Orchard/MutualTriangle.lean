import Orchard.MutualWitness

/-!
# No mutual triangle on the repeated orbit

Take a fourth site just after one endpoint of a strip interval.
It belongs to exactly one of the three pairwise open arcs.
Separation from an external original would therefore change on
exactly one side of a closed circuit, an impossibility.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Track
open Orchard.Mutual
open Orchard.Dual (Spans same same_swap)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p q r x y : Point}
  {g : Point → G} {κ h : G} {d e f : Run} {i j : ℕ}

variable (a : Track S W κ g p d h)
include a

theorem first_swap (hx : x ∈ S \ W) (hy : y ∈ S)
    (hpy : p ≠ y) (ho : orbit h (g p) = orbit h (g y))
    (hq : d.hasFirst q) (hu : q ≠ y) : same p q x y ↔ same q p x y := by
  obtain ⟨i,hi,rfl⟩ := hq
  exact same_swap (a.label.outside hx i hi) (a.excludes hy hpy ho hi hu)

theorem disjoint (hi : i < d.m) (hj : j < d.m) (ha : arcAt g h p (d.q i) (d.q j) y) :
    ¬arcAt g h (d.q i) p (d.q j) y :=
  arc_disjoint (pos_range _ _ a.per) (pos_range _ _ a.per)
    (pos_range _ _ a.per) (pos_range _ _ a.per) (a.pos_ne hi) (a.pos_ne hj) ha

theorem fourth (hs : Spans S) (hx : x ∈ S \ W)
    (hi : i < j) (hj : j < d.m)
    (b : Track S W κ g (d.q i) e h) (c : Track S W κ g (d.q j) f h)
    (hqp : e.hasFirst p) (hqr : e.hasFirst (d.q j))
    (hrp : f.hasFirst p) (hrq : f.hasFirst (d.q i)) : False := by
  have h₀ : i < d.m := by omega
  have h₁ := a.spacing (i := i) (j := j) rfl rfl hi hj b hqr
  have h₂ : i+1 < d.m := by omega
  have hy := (a.label.valid.central _ h₂).q_mem
  have hpy := (a.label.valid.central _ h₂).pq
  have hqy := a.label.valid.q_ne h₀ h₂ (by omega)
  have hry := a.label.valid.q_ne hj h₂ (by omega)
  have hp := a.main _ h₂
  have hq := (a.main _ h₀).symm.trans hp
  have hr := (a.main _ hj).symm.trans hp
  have ha := a.passes (i := i) (k := i+1) (by omega) h₁ hj
  have hb := b.steady hs hx hy hqy hq hqp hqr hpy hry (a.disjoint h₀ hj ha)
  have hc := c.steady hs hx hy hry hr hrp hrq hpy hqy (a.disjoint hj h₀ ha.symm)
  have hpq := a.first_swap hx hy hpy hp ⟨i,h₀,rfl⟩ hqy
  have hpr := a.first_swap hx hy hpy hp ⟨j,hj,rfl⟩ hry
  have hqr' := b.first_swap hx hy hqy hq hqr hry
  have he := hpq.trans (hb.trans (hqr'.trans (hc.symm.trans hpr.symm)))
  have hn := a.label.valid.jump_path hs a.trace (mem_sdiff.mp hx).1
    (a.label.outside hx) h₁ hj
  exact iff_not_self (he.symm.trans hn)

theorem triangle (hs : Spans S) (hx : x ∈ S \ W)
    (b : Track S W κ g q e h) (c : Track S W κ g r f h)
    (hpq : d.hasFirst q) (hpr : d.hasFirst r)
    (hqp : e.hasFirst p) (hqr : e.hasFirst r)
    (hrp : f.hasFirst p) (hrq : f.hasFirst q) : False := by
  obtain ⟨i,hi,rfl⟩ := hpq
  obtain ⟨j,hj,rfl⟩ := hpr
  rcases lt_trichotomy i j with he|he|he
  · exact a.fourth hs hx he hj b c hqp hqr hrp hrq
  · subst j
    obtain ⟨k,hk,hk'⟩ := hqr
    exact (b.label.valid.central _ hk).pq hk'.symm
  exact a.fourth hs hx he hi c b hrp hrq hqp hqr

end Orchard.RealRows.Track

#print axioms Orchard.RealRows.Track.fourth
#print axioms Orchard.RealRows.Track.triangle
