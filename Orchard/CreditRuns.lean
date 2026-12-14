import Orchard.CreditPartition
import Orchard.RefinedRuns

/-!
# Removing the allowance for every nontriple direction

All endpoints of a good gap lie on exact triple lines through the
pivot. Thus a nontriple direction is an isolated interval, also at
the two ends of the sweep. It has no partners and returns the full
eight units. Summed over all pivots these directions have weight mass.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (CreditFits Run System ArrangementRuns gapCost partition_credit)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point} {K : DirectionTest}

def massAt (S : Finset Point) (p : Point) : ℕ :=
  ((exceptional S).filter fun l => p ∈ l).card

theorem sum_massAt (S : Finset Point) : ∑ p ∈ S, massAt S p = mass S := by
  simp only [massAt,mass,pointsOn,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

namespace Sweep

variable (w : Sweep S p)

def isolated (i : ℕ) : ℕ := if w.L i ∉ tripleLines S then 8 else 0

theorem isolated_sum (hp : p ∈ S) :
    ∑ i ∈ range w.m, w.isolated i = 8 * massAt S p := by
  let U := (range w.m).filter fun i => w.L i ∉ tripleLines S
  have he : U.image w.L = (exceptional S).filter fun l => p ∈ l := by
    ext l
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hm,hn⟩ := mem_filter.mp hi
      obtain ⟨hl,hh⟩ := w.line i (mem_range.mp hm)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,fun h => hn (mem_filter.mpr ⟨hl,h⟩)⟩,hh⟩
    · intro h
      obtain ⟨h,hh⟩ := mem_filter.mp h
      obtain ⟨hl,hn⟩ := mem_filter.mp h
      obtain ⟨hi,hc⟩ := mem_lines.mp hl
      have hp' := mem_pointsOn.mpr ⟨hp,hh⟩
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by
        rw [card_erase_of_mem hp']; omega)
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hq,hlq⟩ := mem_pointsOn.mp hq
      obtain ⟨i,hi',he⟩ := w.cover q (mem_erase.mpr ⟨hne,hq⟩)
      have heq := (line_unique hi hh hlq hne.symm).trans he
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',by
        rw [← heq]
        exact fun h' => hn (mem_tripleLines.mp h').2⟩,heq.symm⟩
  have hu : Set.InjOn w.L ↑U := by
    intro i hi j hj he'
    exact by_contra fun hn => w.distinct _ _ (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) hn he'
  rw [massAt,← he,card_image_of_injOn hu,mul_comm]
  unfold isolated
  rw [← sum_filter]
  exact sum_const_nat fun _ _ => rfl

theorem isolated_fits (hp : p ∈ S) {E : ℕ → Prop}
    (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i)) :
    CreditFits w.m E w.block w.isolated := by
  intro a b hb h
  by_cases hlong : a+2 ≤ b
  · have hw : ∑ i ∈ Ico a b, w.isolated i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨ha,hi⟩ := mem_Ico.mp hi
      have hh (j : ℕ) (hj : a ≤ j) (hj' : j+1 < b) : Patch S (w.A j) 0 :=
        hg j (by omega) (h j hj hj')
      obtain ⟨q,r,hr,he,_⟩ := w.name hlong hb hh ha hi
      have hm : w.L i ∈ tripleLines S := by
        rw [← he]
        exact mem_tripleLines.mpr ⟨⟨p,q,hr.pq,rfl⟩,hr.card⟩
      exact ite_eq_right (not_not.mpr hm)
    rw [hw,zero_add]
    split
    · exact le_rfl
    · have hu : (∑ i ∈ Ico a b, (w.block i).card) ≤ (Ico a b).card * 2 := by
        apply sum_le_card_nsmul _ _ (2 : ℕ)
        intro i hi
        exact w.small_block hp i ((mem_Ico.mp hi).2.trans_le hb)
      rw [Nat.card_Ico] at hu
      omega
  · rw [ite_eq_right (by omega : ¬ a+5 ≤ b),← sum_add_distrib]
    have hu : (∑ i ∈ Ico a b, (w.isolated i + (w.block i).card)) ≤ (Ico a b).card * 8 := by
      apply sum_le_card_nsmul _ _ (8 : ℕ)
      intro i hi
      by_cases ht : w.L i ∈ tripleLines S
      · have := w.small_block hp i ((mem_Ico.mp hi).2.trans_le hb)
        rw [isolated,ite_eq_right (not_not.mpr ht)]
        omega
      · simp [isolated,block,ht]
    rw [Nat.card_Ico] at hu
    omega

end Sweep

def TestRetains (S : Finset Point) (K : DirectionTest) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ (w : Sweep S p) (a b : ℕ), a+5 ≤ b → b ≤ w.m →
    (∀ i, a ≤ i → i+1 < b → K S (w.A i) p (w.L (i+1))) →
    ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ d.partners

def directionPrice (K : DirectionTest) (S : Finset Point) (p : Point) : ℕ :=
  ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), directionLoad K S A p

theorem credited_runs (hK : SymmetricTest K)
    (hg : ∀ ⦃A p l⦄, K S A p l → Good S A) (hr : TestRetains S K) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        directionPrice K S p + 8 + defectDegree S p := by
  obtain ⟨w,hw⟩ := best_direction hK hp
  have hc := w.isolated_fits (E := fun i => K S (w.A i) p (w.L (i+1))) hp fun _ _ h => hg h
  obtain ⟨L,hL,hl⟩ := partition_credit hp hc w.all_blocks (hr hp w)
  rw [w.isolated_sum hp] at hl
  unfold directionPrice
  exact ⟨L,hL,by omega⟩

theorem assemble_credit {b : Point → ℕ}
    (hr : ∀ p ∈ S, ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        b p + 8 + defectDegree S p) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (b p : ℤ)) + 8 * (S.card : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) := by
  have hw (p : Point) : ∃ L : List Run, p ∈ S →
      (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        b p + 8 + defectDegree S p := by
    by_cases hp : p ∈ S
    · obtain ⟨L,hL⟩ := hr p hp
      exact ⟨L,fun _ => hL⟩
    · exact ⟨[],fun h => (hp h).elim⟩
  let c : ArrangementRuns S :=
    ⟨fun p => Classical.choose (hw p),fun p hp => (Classical.choose_spec (hw p) hp).1⟩
  refine ⟨c,?_⟩
  rw [System.total_charge]
  have hc : ∑ p ∈ S, (c.system.pivot p).charge ≤
      ∑ p ∈ S, ((b p : ℤ) + 8 + (defectDegree S p : ℤ) - 8 * (massAt S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (Classical.choose_spec (hw p) hp).2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (∑ p ∈ S, (massAt S p : ℤ)) = (mass S : ℤ) := by
    rw [← Nat.cast_sum,sum_massAt]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    hd,hm,mul_comm (S.card : ℤ) 8] at hc
  exact hc

theorem direction_credit (hK : SymmetricTest K)
    (hg : ∀ ⦃A p l⦄, K S A p l → Good S A) (hr : TestRetains S K) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (directionPrice K S p : ℤ)) + 8 * (S.card : ℤ) +
        2 * (defects S : ℤ) - 8 * (mass S : ℤ) :=
  assemble_credit (b := directionPrice K S) fun _ => credited_runs hK hg hr

theorem refined_credit (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (refinedLoadAt S p : ℤ)) + 8 * (S.card : ℤ) +
        2 * (defects S : ℤ) - 8 * (mass S : ℤ) :=
  direction_credit refined_symmetric (fun _ _ _ h => h.1)
    (fun _ _ w _ _ => w.run_refined hs)

end Orchard.Dual

#print axioms Orchard.Dual.sum_massAt
#print axioms Orchard.Dual.Sweep.isolated_sum
#print axioms Orchard.Dual.Sweep.isolated_fits
#print axioms Orchard.Dual.credited_runs
#print axioms Orchard.Dual.assemble_credit
#print axioms Orchard.Dual.direction_credit
#print axioms Orchard.Dual.refined_credit
