import Orchard.Sparse

/-!
# Initial unconditional bounds for the small orchards

These bounds use pair counts and degree parity alone. A line with four or
more points is allowed throughout. In particular the first even bounds
do not need any theorem on the number of ordinary lines.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {S : Finset Point} {p : Point} {l : Set Point}

/-- All other points on a non-triple line are defect neighbours. -/
theorem degree_on_nontriple (hl : IsLine l) (hc : (pointsOn S l).card ≠ 3)
    (hp : p ∈ pointsOn S l) : (pointsOn S l).card ≤ defectDegree S p + 1 := by
  have h : (pointsOn S l).erase p ⊆ defectNeighbors S p := by
    intro q hq
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    exact (mem_defectNeighbors (mem_pointsOn.mp hp).1).mpr
      (offDiag_subset_defect hl hc (mem_offDiag.mpr ⟨hp, hq, hne.symm⟩))
  rw [← card_erase_add_one hp]
  exact Nat.add_le_add_right (card_le_card h) _

theorem degree_on_high (hl : l ∈ highLines S) (hp : p ∈ pointsOn S l) :
    3 ≤ defectDegree S p := by
  obtain ⟨hi, hc⟩ := mem_highLines.mp hl
  have h := degree_on_nontriple hi (by omega : (pointsOn S l).card ≠ 3) hp
  omega

theorem leaves_avoid_high (hl : l ∈ highLines S) :
    pointsOn S l ⊆ S \ leaves S := by
  intro p hp
  apply mem_sdiff.mpr
  refine ⟨(mem_pointsOn.mp hp).1, ?_⟩
  intro h
  have := degree_on_high hl hp
  have := (mem_filter.mp h).2
  omega

/-- A useful global form of the parity lower bound for even size. -/
theorem even_degree_bound (hn : S.card % 2 = 0) :
    S.card + 2 * (S \ leaves S).card ≤ 2 * defects S := by
  have h : ∑ p ∈ S \ leaves S, 3 ≤ ∑ p ∈ S \ leaves S, defectDegree S p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hs, he⟩ := mem_sdiff.mp hp
    have hd : defectDegree S p ≠ 1 := fun hh => he (mem_filter.mpr ⟨hs, hh⟩)
    have := degree_pos_of_even hs hn
    have := degree_parity hs
    have := card_pos.mpr (show S.Nonempty from ⟨p, hs⟩)
    omega
  have hs : leaves S ⊆ S := filter_subset _ _
  have he := sum_sdiff hs (f := defectDegree S)
  have hl : ∑ p ∈ leaves S, defectDegree S p = (leaves S).card * 1 :=
    sum_const_nat fun _ hp => (mem_filter.mp hp).2
  rw [hl, sum_defectDegree] at he
  rw [sum_const, smul_eq_mul] at h
  have := card_sdiff_add_card_eq_card hs
  omega

theorem even_no_high (hn : S.card % 2 = 0) (hb : 2 * defects S ≤ S.card + 6) :
    highLines S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  have hc := (mem_highLines.mp hl).2
  have hu := card_le_card (leaves_avoid_high hl)
  have := even_degree_bound hn
  omega

theorem even_all_leaves (hn : S.card % 2 = 0) (hb : 2 * defects S = S.card) :
    leaves S = S := by
  have hs : leaves S ⊆ S := filter_subset _ _
  have := even_degree_bound hn
  have := card_sdiff_add_card_eq_card hs
  exact eq_of_subset_of_card_le hs (by omega)

/-- On an odd set, a nonempty defect graph contains at least three edges. -/
theorem odd_defect_min (hn : S.card % 2 = 1) (h : 0 < defects S) : 3 ≤ defects S := by
  have hpos : 0 < (defectPairs S).card := by rw [card_defectPairs]; omega
  obtain ⟨⟨p, q⟩, hpq⟩ := card_pos.mp hpos
  have hp := (mem_defectPairs.mp hpq).1
  change p ∈ S at hp
  have hp' : 2 ≤ defectDegree S p := by
    have h₀ : 0 < defectDegree S p :=
      card_pos.mpr ⟨q, (mem_defectNeighbors hp).mpr hpq⟩
    have := degree_parity hp
    omega
  let A := insert p (defectNeighbors S p)
  have hs : A ⊆ S := by
    apply insert_subset_iff.mpr
    exact ⟨hp, fun _ hr => (mem_defectPairs.mp ((mem_defectNeighbors hp).mp hr)).2.1⟩
  have ha : A.card = defectDegree S p + 1 := by
    apply card_insert_of_notMem
    intro hp'
    exact (mem_defectPairs.mp ((mem_defectNeighbors hp).mp hp')).2.2.1 rfl
  have h₂ : ∑ _ ∈ A, 2 ≤ ∑ r ∈ A, defectDegree S r := by
    apply sum_le_sum
    intro r hr
    rcases mem_insert.mp hr with hr | hpr
    · exact hr.symm ▸ hp'
    · have hrs := hs hr
      have h₀ : 0 < defectDegree S r :=
        card_pos.mpr ⟨p, (mem_defectNeighbors hrs).mpr
          (defectPairs_symm ((mem_defectNeighbors hp).mp hpr))⟩
      have := degree_parity hrs
      omega
  have he := sum_sdiff hs (f := defectDegree S)
  rw [sum_defectDegree] at he
  rw [sum_const, smul_eq_mul, ha] at h₂
  omega

namespace Small

theorem upper_17 (hn : S.card = 17) : triples S ≤ 44 := by
  have he := pair_equation S
  rw [hn] at he
  have hd := odd_defect_min (S := S) (by omega) (by omega)
  omega

theorem upper_18 (hn : S.card = 18) : triples S ≤ 48 := by
  have he := pair_equation S
  rw [hn] at he
  have hd := even_degree_bound (S := S) (by omega)
  omega

theorem upper_19_pair (hn : S.card = 19) : triples S ≤ 57 := by
  have he := pair_equation S
  rw [hn] at he
  omega

theorem upper_20 (hn : S.card = 20) : triples S ≤ 60 := by
  have he := pair_equation S
  rw [hn] at he
  have hd := even_degree_bound (S := S) (by omega)
  omega

end Small
end Orchard

#print axioms Orchard.even_degree_bound
#print axioms Orchard.even_no_high
#print axioms Orchard.odd_defect_min
#print axioms Orchard.Small.upper_17
#print axioms Orchard.Small.upper_18
#print axioms Orchard.Small.upper_19_pair
#print axioms Orchard.Small.upper_20
