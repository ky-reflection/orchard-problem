import Orchard.FrozenLines
import Orchard.ShortCredit

/-!
# Frozen directions always give a full singleton credit

A frozen triple has both adjacent gaps cut in every sweep. An interval
at either end of the sweep works in the same way. The resulting six
units are added to the opening and nontriple credits on one run list.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System ArrangementRuns gapCost)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}

namespace Sweep

variable (w : Sweep S p) {E : ℕ → Prop}

theorem frozen_short (hp : p ∈ S)
    (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i) ∧ Good S (flip (w.A i) p)) :
    6 * (frozenLines S p).card ≤ w.shortTotal E := by
  let U := (range w.m).filter fun i => w.L i ∈ frozenLines S p
  have hs : frozenLines S p ⊆ U.image w.L := by
    intro l hl
    obtain ⟨ht,hpl,_⟩ := mem_filter.mp hl
    obtain ⟨hi,hc⟩ := mem_tripleLines.mp ht
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by
      rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hp,hpl⟩),hc]; decide)
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    obtain ⟨hq,hlq⟩ := mem_pointsOn.mp hq
    obtain ⟨i,hi',he⟩ := w.cover q (mem_erase.mpr ⟨hne,hq⟩)
    have heq := (line_unique hi hpl hlq hne.symm).trans he
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',heq ▸ hl⟩,heq.symm⟩
  have hU (i : ℕ) (hi : i ∈ U) : w.short E i = 6 := by
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨ht,_,hf⟩ := mem_filter.mp hl
    have hm := mem_range.mp hi
    have hleft : i = 0 ∨ ¬ E (i-1) := by
      by_cases he : i = 0
      · exact Or.inl he
      right
      intro h
      have h₁ : i-1+1 < w.m := by omega
      obtain ⟨ha,hp⟩ := w.wall (i-1) h₁
      have hw := w.right (i-1) h₁
      rw [show i-1+1 = i by omega] at hw
      exact hf _ ha hp hw (hg _ h₁ h).1 (hg _ h₁ h).2
    have hright : EndsAt w.m E i := by
      rcases le_or_gt w.m (i+1) with h|h
      · exact Or.inl h
      right
      intro h'
      obtain ⟨ha,hp⟩ := w.wall i h
      exact hf _ ha hp (w.left i h) (hg _ h h').1 (hg _ h h').2
    rw [short,ite_eq_left ht,shortValue,ite_eq_left hleft,ite_eq_left hright]
  have hc := (card_le_card hs).trans card_image_le
  apply le_trans (Nat.mul_le_mul_left 6 hc)
  rw [mul_comm,← sum_const_nat hU]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem frozen_budget (hp : p ∈ S)
    (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i) ∧ Good S (flip (w.A i) p))
    (hr : ∀ a b : ℕ, a+5 ≤ b → b ≤ w.m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ d.partners)
    (hc : 8*(gapCost w.m E + 1) ≤ nextLoadAt S p) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ nextLoadAt S p + defectDegree S p := by
  obtain ⟨L,hL,hl⟩ := w.short_runs E hp (fun i hi h => (hg i hi h).1) hr
  have := w.frozen_short hp hg
  exact ⟨L,hL,by omega⟩

end Sweep

theorem frozen_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ nextLoadAt S p + defectDegree S p := by
  by_cases hc : BrokenCenter S p
  · obtain ⟨w,hw⟩ := best_broken next_symmetric hs hc
    exact w.frozen_budget (E := fun i => NextGate S (w.A i) p (w.L (i+1))) hp
      (fun _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ => w.run_next hs) hw
  obtain ⟨w,hw⟩ := best_end hs hp hc
  have hg (i : ℕ) (hi : i+1 < w.m) : Good S (w.A i) ∧ Good S (flip (w.A i) p) := by
    obtain ⟨ha,hm⟩ := w.wall i hi
    exact ⟨by_contra fun h => hc ⟨_,ha,hm,h⟩,
      by_contra fun h => hc ⟨_,flip_chamber hm,flip_side hm,h⟩⟩
  apply w.frozen_budget (E := w.EndOK) hp (fun i hi _ => hg i hi) _ (by rw [next_intact hc]; exact hw)
  intro a b hab hb h
  exact w.run_end hs hab hb (fun i _ hi => hg i (by omega))
    (fun i ha hi => h i ha (by omega) (by omega))

theorem frozen_credit (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 6 * (frozenCount S : ℤ) ≤
      (∑ p ∈ S, (nextLoadAt S p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) := by
  have hw (p : Point) : ∃ L : List Run, p ∈ S →
      (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ nextLoadAt S p + defectDegree S p := by
    by_cases hp : p ∈ S
    · obtain ⟨L,hL⟩ := frozen_runs hs hp
      exact ⟨L,fun _ => hL⟩
    · exact ⟨[],fun h => (hp h).elim⟩
  choose L h using hw
  let c : ArrangementRuns S := ⟨L,fun p hp => (h p hp).1⟩
  refine ⟨c,?_⟩
  have hc : (∑ p ∈ S, ((c.system.pivot p).charge + 6 * ((frozenLines S p).card : ℤ))) ≤
      ∑ p ∈ S, ((nextLoadAt S p : ℤ) + (defectDegree S p : ℤ) - 8 * (massAt S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (h p hp).2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (∑ p ∈ S, (massAt S p : ℤ)) = (mass S : ℤ) := by
    rw [← Nat.cast_sum,sum_massAt]
  have hf : (∑ p ∈ S, ((frozenLines S p).card : ℤ)) = (frozenCount S : ℤ) := by
    rw [← Nat.cast_sum,frozenCount]
  rw [sum_add_distrib,← mul_sum,hf,sum_sub_distrib,sum_add_distrib,← mul_sum,hd,hm] at hc
  rw [System.total_charge]
  exact hc

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.frozen_short
#print axioms Orchard.Dual.frozen_runs
#print axioms Orchard.Dual.frozen_credit
