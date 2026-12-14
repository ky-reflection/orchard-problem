import Orchard.WiringCycle
import Orchard.OddHalf

/-!
# A strict three-sector obstruction at nineteen points

Twelve ordinary lines and three collinear isolated points would give
three consecutive sectors each attaining its lower bound of four
ordinary crossings. The finite obstruction rules out their composition.
In particular any remaining 53-triple candidate has an isolated arc.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {S T : Finset Point} {X Y : Point → ℝ}

theorem ExactChart.transpose (h : ExactChart T T X Y) : ExactChart T T Y X := by
  refine ⟨⟨h.subset,h.small,fun _ ha _ hb he hf => h.distinct _ ha _ hb hf he,
    ?_,fun _ _ _ _ _ _ _ he => (mem_pointsOn.mp he).1⟩,?_⟩
  · exact fun _ ha _ hb _ hc he => (h.collinear _ ha _ hb _ hc he).symm
  exact fun _ ha _ hb _ hc he => h.reflects _ ha _ hb _ hc he.symm

theorem crossings_transpose (S T : Finset Point) (X Y : Point → ℝ) (d : ℕ) :
    crossings S T Y X d = crossings S T X Y d := by
  ext l
  simp only [crossings,mem_filter]
  constructor
  · rintro ⟨hl,a,ha,b,hb,he,hf⟩
    exact ⟨hl,a,ha,b,hb,he.swap,hf⟩
  rintro ⟨hl,a,ha,b,hb,he,hf⟩
  exact ⟨hl,a,ha,b,hb,he.swap,hf⟩

theorem strict_three_sectors (h : ExactChart T T X Y) (ht : T.card = 16)
    (hx : Twice T X) (hy : Twice T Y) (hz : Twice T (X+Y))
    (hs : T ⊆ S)
    (hw : ∀ a ∈ T, ∀ b ∈ T, X a ≠ X b → Y a ≠ Y b → (X+Y) a ≠ (X+Y) b →
      pointsOn S (line a b) ⊆ T) :
    13 ≤ (ordinaryLines S).card := by
  by_contra! ho
  have hc := sectors_card_le h hs hw
  have hu := h.opposite.minimum (m := 8) ht (by decide) hx.neg hy
  have hv := h.add_right.minimum (m := 8) ht (by decide) hx hz
  have hw := h.add_left.minimum (m := 8) ht (by decide) hz hy
  have h₁ := h.add_right.sortable
  have h₂ := h.add_left.sortable
  have h₃ := h.opposite.transpose.sortable
  rw [show (crossings T T X (X+Y) 2).card = 4 by omega] at h₁
  rw [show (crossings T T (X+Y) Y 2).card = 4 by omega] at h₂
  rw [crossings_transpose T T (-X) Y 2,show (crossings T T (-X) Y 2).card = 4 by omega] at h₃
  exact no_three_saturated ht h.distinct hx hy hz h₁ h₂ h₃

end Orchard.Wiring

namespace Orchard.Small

variable {S : Finset Point}

theorem arc_19_of_twelve (hn : S.card = 19) (hh : highLines S = ∅)
    (ho : (ordinaryLines S).card ≤ 12) : ArcSet (isolated S) := by
  intro p hp q hq hpq r hr hl
  by_contra! he
  obtain ⟨T,X,Y,h,ht,hx,hy,hz,hs,hw⟩ :=
    Wiring.isolated_directions (m := 8) hn (by decide) hh hp hq hr hpq he.1 he.2 hl
  have := Wiring.strict_three_sectors h ht hx hy hz hs hw
  omega

theorem isolated_19_53 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    ArcSet (isolated S) ∧ 7 ≤ (isolated S).card ∧ (isolated S).card ≤ 9 := by
  obtain ⟨hh,_,ho,hc⟩ := remaining_19 hn ht
  have ha := arc_19_of_twelve hn hh ho.le
  exact ⟨ha,hc,strict_arc_bound (m := 8) hn (by decide) ha⟩

end Orchard.Small

#print axioms Orchard.Wiring.strict_three_sectors
#print axioms Orchard.Small.arc_19_of_twelve
#print axioms Orchard.Small.isolated_19_53
