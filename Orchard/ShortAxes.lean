import Orchard.AxisCuts
import Orchard.WiringSharp

/-!
# Short inner sectors in the odd candidate charts

The isolation and arc bounds give a lower bound on the ordinary
degree of the third axis point. Averaging binary distances then
leaves at most three inner ordinary moves at 17/42, four at 19/53
and 21/66, and five at 23/80. The global degree caps apply even
away from the selected chart.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {S : Finset Point} {p : Point}

theorem odd_degree_cap (hn : S.card % 2 = 1) (hp : p ∈ S) :
    defectDegree S p + 2 * S.card ≤ 2 * defects S + 2 * (isolated S).card + 2 := by
  have hh : (∑ _ ∈ S.erase p, 2) ≤
      ∑ x ∈ S.erase p, (defectDegree S x + if defectDegree S x = 0 then 2 else 0) := by
    apply sum_le_sum
    intro x hx
    have := degree_parity (mem_erase.mp hx).2
    split <;> omega
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hp,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul] at hh
  simp only [Nat.cast_id] at hh
  have hs := sum_erase_add _ (defectDegree S) hp
  rw [sum_defectDegree] at hs
  have hle : ((S.erase p).filter fun x => defectDegree S x = 0).card ≤ (isolated S).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  omega

namespace Small
open KM Wiring

def ShortAxis (S : Finset Point) (m b : ℕ) : Prop :=
  ∃ p q r c u, ArcGrid S p q r c u m ∧ 2 ≤ (incidentLines S r 2).card ∧
    innerCount (off S p q) (axisX p q c u) (axisY p q c u) + (incidentLines S r 2).card ≤ b

variable {m b k : ℕ}

theorem choose_short_axis (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (ha : ArcSet (isolated S)) (hk : 1 < k) (hs : k ≤ (isolated S).card)
    (hb : (ordinaryLines S).card * (k*k/2) < k*(k-1)*(b+1)) :
    ShortAxis S m b := by
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq hs
  obtain ⟨p,hp,q,hq,r,c,u,g,he⟩ := short_axis hn hm hh hi (by omega)
  have hr := (mem_pointsOn.mp g.blocker).1
  have hr' : r ∉ isolated S := fun h =>
    (ha _ (hi hp) _ (hi hq) g.ne r h (mem_pointsOn.mp g.blocker).2).elim g.rp g.rq
  have hd : defectDegree S r ≠ 0 := fun h => hr' (mem_filter.mpr ⟨hr,h⟩)
  have := degree_parity hr
  have := ordinary_degree_eq hr hh
  refine ⟨p,q,r,c,u,g,by omega,?_⟩
  rw [hc] at he
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left (he.trans_lt hb) (Nat.zero_le _))

theorem short_17_42 (hn : S.card = 17) (ht : 42 ≤ triples S) :
    ShortAxis S 7 5 ∧ ∀ p ∈ S, defectDegree S p ≤ 4 := by
  obtain ⟨hh,h⟩ := candidates_17 hn (by omega)
  obtain ⟨ha,hl,hu⟩ := isolated_17_42 hn ht
  refine ⟨choose_short_axis hn (by decide) hh ha (by decide : 1 < 7) hl (by omega),?_⟩
  intro p hp
  have := odd_degree_cap (by omega) hp
  have := defects_eq_ordinary hh
  omega

theorem short_19_53 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    ShortAxis S 8 6 ∧ ∀ p ∈ S, defectDegree S p ≤ 6 := by
  obtain ⟨hh,_,ho,_⟩ := remaining_19 hn ht
  obtain ⟨ha,hl,hu⟩ := isolated_19_53 hn ht
  refine ⟨choose_short_axis hn (by decide) hh ha (by decide : 1 < 7) hl (by omega),?_⟩
  intro p hp
  have := odd_degree_cap (by omega) hp
  have := defects_eq_ordinary hh
  omega

theorem isolated_21_66 (hn : S.card = 21) (ht : 66 ≤ triples S) :
    highLines S = ∅ ∧ (ordinaryLines S).card = 12 ∧ ArcSet (isolated S) ∧
      9 ≤ (isolated S).card ∧ (isolated S).card ≤ 10 := by
  have hu := upper_21_66 hn
  have he := pair_equation S
  rw [hn] at he
  have hk := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have ho := defects_eq_ordinary hh
  have ha := isolated_arc (m := 9) hn (by decide) hh (by omega)
  have hi := odd_heavy_count (S := S) (by omega)
  exact ⟨hh,by omega,ha,by omega,strict_arc_bound (m := 9) hn (by decide) ha⟩

theorem short_21_66 (hn : S.card = 21) (ht : 66 ≤ triples S) :
    ShortAxis S 9 6 ∧ ∀ p ∈ S, defectDegree S p ≤ 4 := by
  obtain ⟨hh,ho,ha,hl,hu⟩ := isolated_21_66 hn ht
  refine ⟨choose_short_axis hn (by decide) hh ha (by decide : 1 < 9) hl (by omega),?_⟩
  intro p hp
  have := odd_degree_cap (by omega) hp
  have := defects_eq_ordinary hh
  omega

theorem isolated_23_80 (hn : S.card = 23) (ht : 80 ≤ triples S) :
    highLines S = ∅ ∧ (ordinaryLines S).card = 13 ∧ ArcSet (isolated S) ∧
      10 ≤ (isolated S).card ∧ (isolated S).card ≤ 11 := by
  have hu := upper_23_80 hn
  have he := pair_equation S
  rw [hn] at he
  have hk := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have ho := defects_eq_ordinary hh
  have ha := isolated_arc (m := 10) hn (by decide) hh (by omega)
  have hi := odd_heavy_count (S := S) (by omega)
  exact ⟨hh,by omega,ha,by omega,strict_arc_bound (m := 10) hn (by decide) ha⟩

theorem short_23_80 (hn : S.card = 23) (ht : 80 ≤ triples S) :
    ShortAxis S 10 7 ∧ ∀ p ∈ S, defectDegree S p ≤ 4 := by
  obtain ⟨hh,ho,ha,hl,hu⟩ := isolated_23_80 hn ht
  refine ⟨choose_short_axis hn (by decide) hh ha (by decide : 1 < 10) hl (by omega),?_⟩
  intro p hp
  have := odd_degree_cap (by omega) hp
  have := defects_eq_ordinary hh
  omega

end Small
end Orchard

#print axioms Orchard.odd_degree_cap
#print axioms Orchard.Small.short_17_42
#print axioms Orchard.Small.short_19_53
#print axioms Orchard.Small.short_21_66
#print axioms Orchard.Small.short_23_80
