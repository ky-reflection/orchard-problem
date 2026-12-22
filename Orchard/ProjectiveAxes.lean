import Orchard.SeparationPlane
import Orchard.ShortAxes

/-!
# Seven-point separation applied to ordinary-line cuts

The signed distance estimate controls either the inner budget or
the complementary outer sector. At 17, 21 and 23 points the latter
alternative contradicts the doubled-coordinate lower bound. At 19
points that alternative requires a saturated outer sector.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM Orchard.Small

variable {S I : Finset Point} {m : ℕ}

theorem projective_axis (hn : S.card = 2*m+3) (hm : 0 < m)
    (hh : highLines S = ∅) (hs : I ⊆ isolated S) (hi : 7 ≤ I.card) :
    ∃ p ∈ I, ∃ q ∈ I, ∃ r c u, ArcGrid S p q r c u m ∧
      (8 * (innerCount (off S p q) (axisX p q c u) (axisY p q c u) +
        (incidentLines S r 2).card) ≤ 3 * (ordinaryLines S).card ∨
       8 * (outerSector (off S p q) (axisX p q c u) (axisY p q c u)).card ≤
        3 * (ordinaryLines S).card) := by
  obtain ⟨t,ht⟩ := Projection.separating S
  obtain ⟨f,g,hf⟩ := frames S
  have hu (p : Point) (hp : p ∈ I) := orient_ne ht (mem_filter.mp (hs hp)).1
  have ha (l : Set Point) (hl : l ∈ ordinaryLines S) (p : Point) (hp : p ∈ I) :
      p ∉ line (f l) (g l) := by
    rw [(hf l hl).2.2]
    exact isolated_off_ordinary (hs hp) hl
  obtain ⟨p,hp,q,hq,hne,he⟩ := Separation.plane_distance (orient S t) f g hi hu ha
  obtain ⟨r,c,u,h⟩ := arc_grid hn hm hh (hs hp) (hs hq) hne
  refine ⟨p,hp,q,hq,r,c,u,h,?_⟩
  change 8 * (Binary.changes _ (signSide S t f g) p q).card ≤ _ ∨
    _ ≤ 8 * (Binary.changes (ordinaryLines S) (signSide S t f g) p q).card at he
  rw [← h.cut_eq ht hf] at he
  have := h.ordinary_count
  omega

end Orchard.Wiring

namespace Orchard.Small
open Wiring KM

variable {S : Finset Point} {m b : ℕ}

theorem projective_alternatives (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (ha : ArcSet (isolated S)) (hi : 7 ≤ (isolated S).card)
    (hb : 3*(ordinaryLines S).card < 8*(b+1)) :
    ShortAxis S m b ∨
      ∃ p q r c u, ArcGrid S p q r c u m ∧
        (outerSector (off S p q) (axisX p q c u) (axisY p q c u)).card ≤ b := by
  obtain ⟨p,hp,q,hq,r,c,u,h,he⟩ := projective_axis hn hm hh (Subset.refl _) hi
  rcases he with he|he
  · have hr := (mem_pointsOn.mp h.blocker).1
    have hr' : r ∉ isolated S := fun hr' =>
      (ha _ hp _ hq h.ne r hr' (mem_pointsOn.mp h.blocker).2).elim h.rp h.rq
    have hd : defectDegree S r ≠ 0 := fun h => hr' (mem_filter.mpr ⟨hr,h⟩)
    have := degree_parity hr
    have := ordinary_degree_eq hr hh
    exact Or.inl ⟨p,q,r,c,u,h,by omega,by omega⟩
  exact Or.inr ⟨p,q,r,c,u,h,by omega⟩

theorem projective_short (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (ha : ArcSet (isolated S)) (hi : 7 ≤ (isolated S).card)
    (hb : 3*(ordinaryLines S).card < 8*(b+1)) (hs : b < (m+1)/2) :
    ShortAxis S m b := by
  rcases projective_alternatives hn hm hh ha hi hb with h|⟨p,q,r,c,u,h,hb'⟩
  · exact h
  exact False.elim (hs.not_ge ((h.outer_minimum hm).trans hb'))

theorem projective_17_42 (hn : S.card = 17) (ht : 42 ≤ triples S) : ShortAxis S 7 3 := by
  obtain ⟨hh,h⟩ := candidates_17 hn (by omega)
  obtain ⟨ha,hi,_⟩ := isolated_17_42 hn ht
  exact projective_short hn (by decide) hh ha hi (by omega) (by decide)

theorem projective_19_53 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    ShortAxis S 8 4 ∨
      ∃ p q r c u, ArcGrid S p q r c u 8 ∧
        (outerSector (off S p q) (axisX p q c u) (axisY p q c u)).card = 4 := by
  obtain ⟨hh,_,ho,hi⟩ := remaining_19 hn ht
  obtain ⟨ha,_,_⟩ := isolated_19_53 hn ht
  rcases projective_alternatives (m:=8) (b:=4) hn (by decide) hh ha hi (by omega) with
    h|⟨p,q,r,c,u,h,hb⟩
  · exact Or.inl h
  exact Or.inr ⟨p,q,r,c,u,h,le_antisymm hb (h.outer_minimum (by decide))⟩

theorem projective_21_66 (hn : S.card = 21) (ht : 66 ≤ triples S) : ShortAxis S 9 4 := by
  obtain ⟨hh,ho,ha,hi,_⟩ := isolated_21_66 hn ht
  exact projective_short hn (by decide) hh ha (by omega) (by omega) (by decide)

theorem projective_23_80 (hn : S.card = 23) (ht : 80 ≤ triples S) : ShortAxis S 10 4 := by
  obtain ⟨hh,ho,ha,hi,_⟩ := isolated_23_80 hn ht
  exact projective_short hn (by decide) hh ha (by omega) (by omega) (by decide)

end Orchard.Small

#print axioms Orchard.Wiring.projective_axis
#print axioms Orchard.Small.projective_17_42
#print axioms Orchard.Small.projective_19_53
#print axioms Orchard.Small.projective_21_66
#print axioms Orchard.Small.projective_23_80
