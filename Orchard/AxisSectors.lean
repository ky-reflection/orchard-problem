import Orchard.IsolatedAxis

/-!
# Partitioning ordinary lines in a three-direction chart

The open sector between the two doubled directions that does not
contain the third direction is called the outer sector here. Its
complement consists of two open sectors and all ordinary lines on r.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

def outerSector (T : Finset Point) (X Y : Point → ℝ) := crossings T T (-X) Y 2
def toDiagonal (T : Finset Point) (X Y : Point → ℝ) := crossings T T X (X+Y) 2
def fromDiagonal (T : Finset Point) (X Y : Point → ℝ) := crossings T T (X+Y) Y 2
def innerCount (T : Finset Point) (X Y : Point → ℝ) :=
  (toDiagonal T X Y).card + (fromDiagonal T X Y).card

theorem sector_cases (X Y : Point → ℝ) (a b : Point) (hx : X a ≠ X b) (hy : Y a ≠ Y b)
    (hz : (X+Y) a ≠ (X+Y) b) :
    Inv (-X) Y a b ∨ Inv X (X+Y) a b ∨ Inv (X+Y) Y a b := by
  simp only [Inv,mul_neg_iff,sub_neg,sub_pos,Pi.neg_apply,Pi.add_apply,neg_lt_neg_iff] at *
  grind

theorem mem_sector_union {T : Finset Point} {X Y : Point → ℝ} {l : Set Point} :
    l ∈ outerSector T X Y ∪ toDiagonal T X Y ∪ fromDiagonal T X Y ↔
      l ∈ ordinaryLines T ∧ ∃ a ∈ T, ∃ b ∈ T, line a b = l ∧
        (Inv (-X) Y a b ∨ Inv X (X+Y) a b ∨ Inv (X+Y) Y a b) := by
  constructor
  · intro hl
    rcases mem_union.mp hl with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
        exact ⟨hu,a,ha,b,hb,hf,.inl he⟩
      obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
      exact ⟨hu,a,ha,b,hb,hf,.inr (.inl he)⟩
    obtain ⟨hu,a,ha,b,hb,he,hf⟩ := mem_filter.mp h
    exact ⟨hu,a,ha,b,hb,hf,.inr (.inr he)⟩
  rintro ⟨hl,a,ha,b,hb,rfl,he|he|he⟩
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,a,ha,b,hb,he,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,a,ha,b,hb,he,rfl⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hl,a,ha,b,hb,he,rfl⟩)

theorem sector_union_card {T : Finset Point} {X Y : Point → ℝ} (h : ExactChart T T X Y) :
    (outerSector T X Y ∪ toDiagonal T X Y ∪ fromDiagonal T X Y).card =
      (outerSector T X Y).card + innerCount T X Y := by
  have hab : Disjoint (outerSector T X Y) (toDiagonal T X Y) :=
    disjoint_sectors h.opposite fun a b he => ((split_sign X Y a b).1 he).1
  have hac : Disjoint (outerSector T X Y) (fromDiagonal T X Y) :=
    disjoint_sectors h.opposite fun a b he => ((split_sign X Y a b).1 he).2
  have hbc : Disjoint (toDiagonal T X Y) (fromDiagonal T X Y) :=
    disjoint_sectors h.add_right fun a b => (split_sign X Y a b).2.1
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),
    card_union_of_disjoint hab,Nat.add_assoc,innerCount]

namespace ArcGrid

variable {S : Finset Point} {p q r c : Point} {u : ℝ} {m : ℕ} (g : ArcGrid S p q r c u m)
include g
local notation "T" => off S p q
local notation "X" => axisX p q c u
local notation "Y" => axisY p q c u

theorem sectors :
    outerSector T X Y ∪ toDiagonal T X Y ∪ fromDiagonal T X Y =
      (ordinaryLines S).filter fun l => r ∉ l := by
  ext l
  rw [mem_sector_union,mem_filter]
  constructor
  · rintro ⟨hl,a,ha,b,hb,rfl,he⟩
    obtain ⟨hp,hq,hr⟩ := (g.avoids_iff ha hb).mpr ((split_sign X Y a b).2.2 he)
    rw [mem_ordinaryLines,g.points_of_avoids hp hq hr]
    exact ⟨mem_ordinaryLines.mp hl,hr⟩
  rintro ⟨hl,hr⟩
  have hp := isolated_off_ordinary g.left hl
  have hq := isolated_off_ordinary g.right hl
  have hs := g.finite_of_avoids hp hq hr
  have hf : l ∈ ordinaryLines T := by
    rw [mem_ordinaryLines,← g.points_of_avoids hp hq hr]
    exact mem_ordinaryLines.mp hl
  obtain ⟨hi,hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  have he := line_unique hi (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 hne
  have hw := (g.avoids_iff (hs ha) (hs hb)).mp (he ▸
    (show p ∉ l ∧ q ∉ l ∧ r ∉ l from ⟨hp,hq,hr⟩))
  exact ⟨hf,a,hs ha,b,hs hb,he.symm,sector_cases X Y a b hw.1 hw.2.1 hw.2.2⟩

theorem ordinary_count :
    (outerSector T X Y).card + innerCount T X Y + (incidentLines S r 2).card =
      (ordinaryLines S).card := by
  rw [← sector_union_card g.chart,g.sectors,Nat.add_comm]
  exact card_filter_add_card_filter_not (s := ordinaryLines S) (fun l => r ∈ l)

theorem outer_minimum (hm : 0 < m) : (m+1)/2 ≤ (outerSector T X Y).card :=
  g.chart.opposite.minimum g.size hm g.horizontal.neg g.vertical

end ArcGrid
end Orchard.Wiring

#print axioms Orchard.Wiring.ArcGrid.ordinary_count
#print axioms Orchard.Wiring.ArcGrid.outer_minimum
