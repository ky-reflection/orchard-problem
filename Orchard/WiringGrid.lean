import Orchard.WiringSector
import Orchard.SmallSurplus

/-!
# The two sectors of a paired grid

An ordinary edge joining leaves serves as the line at infinity.
Every other ordinary line appears in exactly one of the two sectors.
Its two local incidences are counted at finite cells.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

structure LeafGrid (S : Finset Point) (p q c : Point) (m : ℕ) : Prop
    extends PairedGrid S p q c m where
  small : highLines S = ∅
  edge : line p q ∈ ordinaryLines S
  left : p ∈ leaves S
  right : q ∈ leaves S

variable {S T : Finset Point} {p q c a b : Point} {l : Set Point}
  {X Y : Point → ℝ} {m d : ℕ}

theorem sides_disjoint (h : Chart S T X Y) :
    Disjoint (crossings S T X Y d) (crossings S T (-X) Y d) := by
  apply disjoint_left.mpr
  intro l h₁ h₂
  obtain ⟨_,a,ha,b,hb,he,rfl⟩ := mem_filter.mp h₁
  obtain ⟨_,c,hc,z,hz,hf,hl⟩ := mem_filter.mp h₂
  have hc' : c ∈ pointsOn S (line a b) :=
    mem_pointsOn.mpr ⟨h.subset hc, hl ▸ left_mem_line c z⟩
  have hz' : z ∈ pointsOn S (line a b) :=
    mem_pointsOn.mpr ⟨h.subset hz,hl ▸ right_mem_line c z⟩
  have hn := h.all_inv ha hb he hc' hz' hf.ne
  simp only [Inv,Pi.neg_apply] at hn hf
  linarith only [hn,hf]

theorem leaf_edge_forced (ha : p ∈ leaves S) (hb : q ∈ S) (hpq : p ≠ q)
    (he : line p q ∈ ordinaryLines S) (hl : l ∈ ordinaryLines S) (hp : p ∈ l) :
    l = line p q := by
  have hp₀ := (mem_filter.mp ha).1
  obtain ⟨b,hb',hpb,rfl⟩ := matched_end hl (mem_pointsOn.mpr ⟨hp₀,hp⟩)
  have ho : (p,q) ∈ defectPairs S :=
    mem_defectPairs.mpr ⟨hp₀,hb,hpq,by rw [(mem_ordinaryLines.mp he).2]; decide⟩
  have ho' : (p,b) ∈ defectPairs S :=
    mem_defectPairs.mpr ⟨hp₀,hb',hpb,by rw [(mem_ordinaryLines.mp hl).2]; decide⟩
  rw [Small.leaf_unique ha ho' ho]

namespace LeafGrid

variable (g : LeafGrid S p q c m)
include g

theorem ne : p ≠ q := fun he => (mem_off.mp g.third).2 (by simp [he,Collinear])

theorem outside_edge (hl : l ∈ ordinaryLines S) (hne : l ≠ line p q) : p ∉ l ∧ q ∉ l := by
  have he : line q p ∈ ordinaryLines S := by rw [flipped_line g.ne]; exact g.edge
  exact ⟨fun hp => hne (leaf_edge_forced g.left g.second g.ne g.edge hl hp),
    fun hq => hne ((leaf_edge_forced g.right g.first g.ne.symm he hl hq).trans (flipped_line g.ne))⟩

theorem avoids_iff (ha : a ∈ off S p q) (hb : b ∈ off S p q) :
    (p ∉ line a b ∧ q ∉ line a b) ↔
      (coord p q c a ≠ coord p q c b ∧ coord q p c a ≠ coord q p c b) := by
  have h₀ := (mem_off.mp g.third).2
  have h₁ := (mem_off.mp ha).2
  have h₂ := (mem_off.mp hb).2
  rw [← area_ne_iff,← area_ne_iff]
  simp only [ne_eq,area_eq_zero,← coord_eq_iff h₀ h₁ h₂,
    ← coord_eq_iff (outside_swap h₀) (outside_swap h₁) (outside_swap h₂)]
  exact and_congr ne_comm ne_comm

theorem finite_of_avoids (hp : p ∉ l) (hq : q ∉ l) : pointsOn S l ⊆ off S p q := by
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_pointsOn.mp ha
  refine mem_off.mpr ⟨ha,?_⟩
  intro h
  have hc := (mem_ordinaryLines.mp g.edge).2
  have h₃ : 2 < (pointsOn S (line p q)).card := two_lt_card.mpr
    ⟨p,mem_pointsOn.mpr ⟨g.first,left_mem_line _ _⟩,q,mem_pointsOn.mpr ⟨g.second,right_mem_line _ _⟩,
      a,mem_pointsOn.mpr ⟨ha,h⟩,g.ne,fun e => hp (e.symm ▸ ha'),fun e => hq (e.symm ▸ ha')⟩
  omega

theorem chart : Chart S (off S p q) (coord p q c) (coord q p c) := by
  refine ⟨filter_subset _ _,g.small,?_,?_,?_⟩
  · exact fun _ ha _ hb hx hy => g.distinct ha hb (Prod.ext hx hy)
  · exact fun _ ha _ hb _ hd e => (g.collinear _ ha _ hb _ hd).mpr (mem_line.mp e)
  intro a ha b hb hx hy
  have he := (g.avoids_iff ha hb).mpr ⟨hx,hy⟩
  exact g.finite_of_avoids he.1 he.2

theorem sides (hd : 2 ≤ d) :
    crossings S (off S p q) (coord p q c) (coord q p c) d ∪
    crossings S (off S p q) (-(coord p q c)) (coord q p c) d =
    (linesOfSize S d).filter fun l => p ∉ l ∧ q ∉ l := by
  ext l
  rw [mem_union,mem_filter]
  constructor
  · rintro (hl|hl)
    · obtain ⟨hl,a,ha,b,hb,hx,rfl⟩ := mem_filter.mp hl
      exact ⟨hl,(g.avoids_iff ha hb).mpr ⟨hx.xne,hx.yne⟩⟩
    obtain ⟨hl,a,ha,b,hb,hx,rfl⟩ := mem_filter.mp hl
    exact ⟨hl,(g.avoids_iff ha hb).mpr ⟨fun e => hx.xne (congrArg Neg.neg e),hx.yne⟩⟩
  rintro ⟨hl,hp,hq⟩
  have hs := g.finite_of_avoids hp hq
  obtain ⟨hi,hc⟩ := (mem_linesOfSize hd).mp hl
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  have he := line_unique hi (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 hab
  have hx := (g.avoids_iff (hs ha) (hs hb)).mp (he ▸ (show p ∉ l ∧ q ∉ l from ⟨hp,hq⟩))
  have hn := mul_ne_zero (sub_ne_zero.mpr hx.1.symm) (sub_ne_zero.mpr hx.2.symm)
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact .inl (mem_filter.mpr ⟨hl,a,hs ha,b,hs hb,hn,he.symm⟩)
  refine .inr (mem_filter.mpr ⟨hl,a,hs ha,b,hs hb,?_,he.symm⟩)
  simp only [Inv,Pi.neg_apply]
  linarith only [hn]

theorem ordinary_union :
    crossings S (off S p q) (coord p q c) (coord q p c) 2 ∪
    crossings S (off S p q) (-(coord p q c)) (coord q p c) 2 =
    (ordinaryLines S).erase (line p q) := by
  rw [g.sides (by decide : 2 ≤ 2)]
  ext l
  rw [mem_filter,mem_erase]
  constructor
  · rintro ⟨hl,hp,_⟩
    exact ⟨fun e => hp (e.symm ▸ left_mem_line p q),hl⟩
  exact fun h => ⟨h.2,g.outside_edge h.2 h.1⟩

theorem ordinary_count :
    (crossings S (off S p q) (coord p q c) (coord q p c) 2).card +
      (crossings S (off S p q) (-(coord p q c)) (coord q p c) 2).card + 1 =
      (ordinaryLines S).card := by
  rw [← card_union_of_disjoint (sides_disjoint g.chart),g.ordinary_union,card_erase_add_one g.edge]

theorem event_split (ha : a ∈ off S p q) :
    (events S (off S p q) (coord p q c) (coord q p c) a 2).card +
      (events S (off S p q) (-(coord p q c)) (coord q p c) a 2).card =
      (incidentLines S a 2).card := by
  rw [events,events,← card_union_of_disjoint
    ((sides_disjoint g.chart).mono (filter_subset _ _) (filter_subset _ _)),← filter_union,g.ordinary_union]
  have he : a ∉ line p q := (mem_off.mp ha).2
  rw [filter_erase,erase_eq_of_notMem (by simp [he])]
  rfl

theorem needs_total (hn : S.card % 2 = 0) :
    (needs (off S p q) (coord p q c) (coord q p c)).card +
      (needs (off S p q) (-(coord p q c)) (coord q p c)).card = 2*m := by
  let T := off S p q
  let X := coord p q c
  let Y := coord q p c
  have he : needs T (-X) Y = T \ needs T X Y := by
    ext a
    by_cases ha : a ∈ T
    · rw [mem_sdiff,and_iff_right ha,g.chart.flip.rank_parity ha,g.chart.rank_parity ha]
      have hs := (mem_off.mp ha).1
      have := g.event_split ha
      have := incident_partition_no_high hs g.small
      have := card_pos.mpr (show S.Nonempty from ⟨a,hs⟩)
      omega
    simp [needs,ha]
  change (needs T X Y).card + (needs T (-X) Y).card = _
  rw [he,add_comm,card_sdiff_add_card_eq_card (show needs T X Y ⊆ T from filter_subset _ _)]
  exact g.size

theorem extra_total (he : 2 * defects S = S.card + 6) :
    extra S (off S p q) (coord p q c) (coord q p c) +
      extra S (off S p q) (-(coord p q c)) (coord q p c) = 3 := by
  have hs := off_card S p q
  rw [(mem_ordinaryLines.mp g.edge).2,g.size] at hs
  have := g.needs_total (by omega)
  have := g.ordinary_count
  have := g.chart.ordinary_split
  have := g.chart.flip.ordinary_split
  rw [defects_eq_ordinary g.small] at he
  omega

end LeafGrid

/-- The three-unit budget is split between complementary sectors.
Both congruences are deduced without any genericity of slopes. -/
structure ThreeExtra (S T : Finset Point) (X Y : Point → ℝ) (m : ℕ) : Prop where
  chart : Chart S T X Y
  opposite : Chart S T (-X) Y
  sum : (needs T X Y).card + (needs T (-X) Y).card = 2*m
  first : (needs T X Y).card % 2 = 0 ∧
    inversionCount T X Y = (needs T X Y).card / 2 + extra S T X Y + 3*(crossings S T X Y 3).card
  second : (needs T (-X) Y).card % 2 = 0 ∧
    inversionCount T (-X) Y = (needs T (-X) Y).card / 2 + extra S T (-X) Y + 3*(crossings S T (-X) Y 3).card
  total : extra S T X Y + extra S T (-X) Y = 3
  cheap : extra S T X Y ≤ 1 ∨ extra S T (-X) Y ≤ 1

theorem LeafGrid.three_extra (g : LeafGrid S p q c m) (he : 2 * defects S = S.card + 6) :
    ThreeExtra S (off S p q) (coord p q c) (coord q p c) m := by
  have ht := g.extra_total he
  exact ⟨g.chart,g.chart.flip,g.needs_total (by omega),g.chart.sector_count,
    g.chart.flip.sector_count,ht,by omega⟩

end Orchard.Wiring

namespace Orchard.Small
open KM Wiring

variable {S : Finset Point} {m : ℕ}

theorem Surplus.two_sectors (h : Surplus S) (hn : S.card = 2*m+2) :
    ∃ p q c, LeafGrid S p q c m ∧ ThreeExtra S (off S p q) (coord p q c) (coord q p c) m := by
  have hl := h.large
  have hs := paired_of_surplus h.even (by omega) h.size.le
  obtain ⟨p,hp,q,hq,hpq,he⟩ := hs.pair
  obtain ⟨c,g⟩ := from_leaf_pair hp hq hpq he hn (by omega)
  have hg : LeafGrid S p q c m := ⟨g,h.small,he,hp,hq⟩
  exact ⟨p,q,c,hg,hg.three_extra h.size⟩

theorem two_sectors_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    ∃ p q c, LeafGrid S p q c 8 ∧ ThreeExtra S (off S p q) (coord p q c) (coord q p c) 8 :=
  (surplus_18 hn ht).two_sectors hn

theorem two_sectors_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    ∃ p q c, LeafGrid S p q c 9 ∧ ThreeExtra S (off S p q) (coord p q c) (coord q p c) 9 :=
  (surplus_20 hn ht).two_sectors hn

end Orchard.Small

#print axioms Orchard.Wiring.LeafGrid.chart
#print axioms Orchard.Wiring.LeafGrid.event_split
#print axioms Orchard.Wiring.LeafGrid.extra_total
#print axioms Orchard.Small.two_sectors_18
#print axioms Orchard.Small.two_sectors_20
