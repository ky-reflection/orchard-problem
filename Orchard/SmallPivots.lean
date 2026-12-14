import Orchard.SmallOdd
import Orchard.KMEquality

/-!
# Actual pivots for the odd and even small-case charts

On the odd side a zero-defect point can be specified in advance.
Its lines towards the other isolated vertices cannot all contain
vertices of defect degree four or more. On the even side the top
count forces four distinguished cells for every ordinary axis pair.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
variable {S : Finset Point} {p q : Point}

def heavyVertices (S : Finset Point) := S.filter fun p => 4 ≤ defectDegree S p

theorem odd_heavy_count (hn : S.card % 2 = 1) :
    S.card + (heavyVertices S).card ≤ defects S + (isolated S).card := by
  have h : ∑ p ∈ S, (2 + if 4 ≤ defectDegree S p then 2 else 0) ≤
      ∑ p ∈ S, (defectDegree S p + if defectDegree S p = 0 then 2 else 0) := by
    apply sum_le_sum
    intro p hp
    have := degree_parity hp
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_defectDegree] at h
  simp only [sum_const, smul_eq_mul] at h
  unfold heavyVertices isolated
  omega

theorem isolated_line (hp : p ∈ isolated S) (hq : q ∈ S) (hne : p ≠ q) :
    line p q ∈ tripleLines S := by
  obtain ⟨_, he⟩ := mem_filter.mp hp
  change (defectNeighbors S p).card = 0 at he
  by_contra h
  have hh : q ∈ defectNeighbors S p := mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hq⟩, h⟩
  rw [card_eq_zero.mp he] at hh
  exact notMem_empty _ hh

theorem heavy_ne_isolated (hp : p ∈ heavyVertices S) (hq : q ∈ isolated S) : p ≠ q := by
  intro he
  subst q
  have := (mem_filter.mp hp).2
  have := (mem_filter.mp hq).2
  omega

theorem odd_pivot (hn : S.card % 2 = 1) (hd : defects S + 2 ≤ S.card)
    (hp : p ∈ isolated S) :
    ∃ q ∈ isolated S, p ≠ q ∧ line p q ∈ tripleLines S ∧
      ∀ r ∈ pointsOn S (line p q), defectDegree S r ≤ 2 := by
  let A := (isolated S).erase p
  let B := (heavyVertices S).image (line p)
  have hex : ∃ q ∈ A, line p q ∉ B := by
    by_contra! h
    have hinj : Set.InjOn (line p) ↑A := by
      intro q hq q' hq' he
      by_contra hne
      obtain ⟨r, hr, hr'⟩ := mem_image.mp (h q hq)
      obtain ⟨hqp, hqi⟩ := mem_erase.mp hq
      obtain ⟨hqp', hqi'⟩ := mem_erase.mp hq'
      have hq₀ := (mem_filter.mp hqi).1
      have he₀ : 3 < (pointsOn S (line p q)).card := by
        apply three_lt_card.mpr
        refine ⟨p, mem_pointsOn.mpr ⟨(mem_filter.mp hp).1, left_mem_line _ _⟩,
          q, mem_pointsOn.mpr ⟨hq₀, right_mem_line _ _⟩,
          q', mem_pointsOn.mpr ⟨(mem_filter.mp hqi').1, ?_⟩,
          r, mem_pointsOn.mpr ⟨(mem_filter.mp hr).1, ?_⟩, hqp.symm, hqp'.symm,
          (heavy_ne_isolated hr hp).symm, hne, (heavy_ne_isolated hr hqi).symm,
          (heavy_ne_isolated hr hqi').symm⟩
        · rw [he]
          exact right_mem_line _ _
        · rw [← hr']
          exact right_mem_line _ _
      exact he₀.ne ((mem_tripleLines.mp (isolated_line hp hq₀ hqp.symm)).2.symm)
    have h₁ : A.card ≤ B.card := card_le_card_of_injOn (line p) h hinj
    have h₂ : B.card ≤ (heavyVertices S).card := card_image_le
    have h₃ := odd_heavy_count hn
    have h₄ : A.card + 1 = (isolated S).card := card_erase_add_one hp
    omega
  obtain ⟨q, hq, he⟩ := hex
  obtain ⟨hne, hq⟩ := mem_erase.mp hq
  have hm := isolated_line hp (mem_filter.mp hq).1 hne.symm
  refine ⟨q, hq, hne.symm, hm, ?_⟩
  intro r hr
  obtain ⟨hr, hr'⟩ := mem_pointsOn.mp hr
  have h₀ := degree_parity hr
  by_contra! h
  have hh : r ∈ heavyVertices S := mem_filter.mpr ⟨hr, by omega⟩
  apply he
  exact mem_image.mpr ⟨r, hh, (line_unique (mem_tripleLines.mp hm).1 (left_mem_line _ _) hr'
    (heavy_ne_isolated hh hp).symm).symm⟩

namespace Small

def OddAxes (S : Finset Point) : Prop :=
  ∃ p ∈ isolated S, ∃ q ∈ isolated S, p ≠ q ∧ line p q ∈ tripleLines S ∧
    ∀ r ∈ pointsOn S (line p q), (incidentLines S r 2).card ≤ 2

theorem odd_axes (hn : S.card % 2 = 1) (hd : defects S + 2 ≤ S.card)
    (hh : highLines S = ∅) : OddAxes S := by
  have h := odd_heavy_count hn
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (isolated S).card by omega)
  obtain ⟨q, hq, hne, hl, hc⟩ := odd_pivot hn hd hp
  exact ⟨p, hp, q, hq, hne, hl, fun r hr =>
    (ordinary_degree_eq (mem_pointsOn.mp hr).1 hh).le.trans (hc r hr)⟩

theorem axes_17 (hn : S.card = 17) (ht : 41 ≤ triples S) : OddAxes S := by
  have he := pair_equation S
  rw [hn] at he
  exact odd_axes (by omega) (by omega) (candidates_17 hn ht).1

theorem axes_19 (hn : S.card = 19) (ht : 53 ≤ triples S) : OddAxes S := by
  have he := pair_equation S
  rw [hn] at he
  exact odd_axes (by omega) (by omega) (candidates_19 hn ht).1

theorem perfect_of_count (hn : S.card % 2 = 0) (ht : 2 * defects S = S.card) :
    KM.Perfect S := by
  have hh := even_no_high hn (by omega)
  have hl := even_all_leaves hn ht
  intro p hp
  rw [ordinary_degree_eq hp hh]
  have h : p ∈ leaves S := hl.symm ▸ hp
  exact (mem_filter.mp h).2

theorem perfect_18 (hn : S.card = 18) (ht : triples S = 48) : KM.Perfect S := by
  have he := pair_equation S
  rw [hn, ht] at he
  exact perfect_of_count (by omega) (by omega)

theorem perfect_20 (hn : S.card = 20) (ht : triples S = 60) : KM.Perfect S := by
  have he := pair_equation S
  rw [hn, ht] at he
  exact perfect_of_count (by omega) (by omega)

end Small
end Orchard

#print axioms Orchard.odd_pivot
#print axioms Orchard.Small.axes_17
#print axioms Orchard.Small.axes_19
#print axioms Orchard.Small.perfect_18
#print axioms Orchard.Small.perfect_20
