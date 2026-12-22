import Orchard.CoarseTail
import Mathlib.Order.Interval.Finset.Nat

/-!
# Paying for paths cut at bad gaps

At a pivot take a linear order of the directions. Cut at each bad gap.
Every block of at least five directions gives one retained run. A
shorter block costs at most eight omitted partners instead. The bound
uses only containment, so overlaps cannot increase the payment.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {S : Finset Point} {p : Point} {m a b i : ℕ}
  {f : ℕ → Finset Point} {E : ℕ → Prop}

def gapCost (m : ℕ) (E : ℕ → Prop) : ℕ :=
  ((Finset.range (m-1)).filter fun i => ¬ E i).card

private def failures (E : ℕ → Prop) (a b : ℕ) : Finset ℕ :=
  (Ico a (b-1)).filter fun i => ¬ E i

private theorem mem_failures : i ∈ failures E a b ↔ a ≤ i ∧ i+1 < b ∧ ¬ E i := by
  simp only [failures,mem_filter,mem_Ico]
  exact ⟨fun h => ⟨h.1.1,by omega,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2.2⟩⟩

private theorem split_failures (hi : i ∈ failures E a b) :
    (failures E a (i+1)).card + (failures E (i+1) b).card + 1 ≤ (failures E a b).card := by
  let X := failures E a (i+1)
  let Y := failures E (i+1) b
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro j hx hy
    have := (mem_failures.mp hx).2.1
    have := (mem_failures.mp hy).1
    omega
  have hn : i ∉ X ∪ Y := by
    intro hm
    rcases mem_union.mp hm with hx | hy
    · have := (mem_failures.mp hx).2.1
      omega
    · have := (mem_failures.mp hy).1
      omega
  have hs : insert i (X ∪ Y) ⊆ failures E a b := by
    obtain ⟨ha,hb,_⟩ := mem_failures.mp hi
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hi
    apply mem_failures.mpr
    rcases mem_union.mp h with hx | hy
    · obtain ⟨h₁,h₂,h₃⟩ := mem_failures.mp hx
      exact ⟨h₁,by omega,h₃⟩
    · obtain ⟨h₁,h₂,h₃⟩ := mem_failures.mp hy
      exact ⟨by omega,h₂,h₃⟩
  have he := card_le_card hs
  rw [card_insert_of_notMem hn,card_union_of_disjoint hd] at he
  exact he

theorem System.union_append (X Y : List (Finset Point)) :
    System.union (X ++ Y) = System.union X ∪ System.union Y := by
  induction X with
  | nil => simp [System.union]
  | cons T X ih => simp [System.union,ih,union_assoc]

private def sector (f : ℕ → Finset Point) (a b : ℕ) := (Ico a b).biUnion f

private theorem split_omissions (f : ℕ → Finset Point) (X Y : List Run)
    (a b t : ℕ) :
    (sector f a b \ System.union ((X ++ Y).map Run.partners)).card ≤
      (sector f a t \ System.union (X.map Run.partners)).card +
      (sector f t b \ System.union (Y.map Run.partners)).card := by
  rw [List.map_append,System.union_append]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hm
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  apply mem_union.mpr
  rcases lt_or_ge j t with ht | ht
  · exact Or.inl (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨ha,ht⟩,hf⟩,
      fun he => hn (mem_union.mpr (Or.inl he))⟩)
  · exact Or.inr (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨ht,hb⟩,hf⟩,
      fun he => hn (mem_union.mpr (Or.inr he))⟩)

private theorem partition_segment (hcard : ∀ i, i < m → (f i).card ≤ 2)
    (hrun : ∀ a b : ℕ, a+5 ≤ b → b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → f i ⊆ d.partners)
    (a b : ℕ) (hb : b ≤ m) :
    ∃ L : List Run, (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (sector f a b \ System.union (L.map Run.partners)).card ≤
        8*((failures E a b).card+1) := by
  by_cases hlong : a+5 ≤ b
  · by_cases hbad : (failures E a b).Nonempty
    · obtain ⟨i,hi⟩ := hbad
      obtain ⟨ha,ht,_⟩ := mem_failures.mp hi
      obtain ⟨X,hX,hx⟩ := partition_segment hcard hrun a (i+1) (by omega)
      obtain ⟨Y,hY,hy⟩ := partition_segment hcard hrun (i+1) b hb
      refine ⟨X ++ Y,?_,?_⟩
      · intro d hd
        exact (List.mem_append.mp hd).elim (hX d) (hY d)
      · rw [List.length_append]
        have := split_failures hi
        have := split_omissions f X Y a b (i+1)
        omega
    · obtain ⟨d,hd,hcov⟩ := hrun a b hlong hb (by
        intro i hi hj
        exact by_contra fun hn => hbad ⟨i,mem_failures.mpr ⟨hi,hj,hn⟩⟩)
      have hsub : sector f a b ⊆ d.partners := by
        intro q hq
        obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hq
        exact hcov i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 hf
      refine ⟨[d],by simpa using hd,?_⟩
      simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,System.union,
        union_empty,sdiff_eq_empty_iff_subset.mpr hsub,card_empty]
      omega
  · have hu : (sector f a b).card ≤ (Ico a b).card * 2 := by
      apply card_biUnion_le_card_mul
      intro i hi
      exact hcard i (lt_of_lt_of_le (mem_Ico.mp hi).2 hb)
    rw [Nat.card_Ico] at hu
    refine ⟨[],by simp,?_⟩
    simp only [List.length_nil,List.map_nil,System.union,sdiff_empty]
    omega
termination_by b - a
decreasing_by all_goals omega

theorem partition_runs (hp : p ∈ S) (hcard : ∀ i, i < m → (f i).card ≤ 2)
    (hcover : ∀ q ∈ S.erase p, line p q ∈ tripleLines S → ∃ i, i < m ∧ q ∈ f i)
    (hrun : ∀ a b : ℕ, a+5 ≤ b → b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → f i ⊆ d.partners) :
    ∃ L : List Run, (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(gapCost m E+1)+defectDegree S p := by
  obtain ⟨L,hL,hl⟩ := partition_segment hcard hrun 0 m le_rfl
  refine ⟨L,hL,?_⟩
  let U := System.union (L.map Run.partners)
  have hs : S.erase p \ U ⊆ (sector f 0 m \ U) ∪ defectNeighbors S p := by
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    apply mem_union.mpr
    by_cases ht : line p q ∈ tripleLines S
    · obtain ⟨i,hi,hf⟩ := hcover q hm ht
      exact Or.inl (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,hi⟩,hf⟩,hn⟩)
    · obtain ⟨hne,hq'⟩ := mem_erase.mp hm
      refine Or.inr ((mem_defectNeighbors hp).mpr
        (mem_defectPairs.mpr ⟨hp,hq',hne.symm,?_⟩))
      exact fun he => ht (mem_tripleLines.mpr ⟨⟨p,q,hne.symm,rfl⟩,he⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  dsimp only [U] at hu
  rw [failures,Nat.Ico_zero_eq_range] at hl
  unfold gapCost defectDegree
  omega

variable {B : Point → ℕ} {D : ℤ}

theorem assemble_runs
    (hr : ∀ p ∈ S, ∃ L : List Run, (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(B p+1)+defectDegree S p) :
    ∃ c : ArrangementRuns S, OrchardLosses.total c.system.pivots OrchardTail.Pivot.charge ≤
      8 * (∑ p ∈ S, (B p : ℤ)) + 8 * (S.card : ℤ) + 2 * (defects S : ℤ) := by
  have hw (p : Point) : ∃ L : List Run, p ∈ S →
      (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(B p+1)+defectDegree S p := by
    by_cases hp : p ∈ S
    · obtain ⟨L,hL⟩ := hr p hp
      exact ⟨L,fun _ => hL⟩
    · exact ⟨[],fun h => (hp h).elim⟩
  let c : ArrangementRuns S :=
    ⟨fun p => Classical.choose (hw p),fun p hp => (Classical.choose_spec (hw p) hp).1⟩
  refine ⟨c,?_⟩
  rw [System.total_charge]
  have hc : ∑ p ∈ S, (c.system.pivot p).charge ≤
      ∑ p ∈ S, (8 * (B p : ℤ) + 8 + (defectDegree S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (Classical.choose_spec (hw p) hp).2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hd,
    mul_comm (S.card : ℤ) 8] at hc
  exact hc

theorem upper_of_runs (hD : 0 ≤ D) (hn : 3*((8*D+10)*(8*D+10)) ≤ (S.card : ℤ))
    (hs : (∑ p ∈ S, (B p : ℤ)) ≤ D * (S.card : ℤ))
    (hr : ∀ p ∈ S, ∃ L : List Run, (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(B p+1)+defectDegree S p) :
    triples S ≤ formula S.card := by
  obtain ⟨c,hc⟩ := assemble_runs hr
  by_contra he
  have hv : Violates S := not_le.mp he
  have hb : (defects S : ℤ) ≤ (S.card : ℤ) := by have := hv.budget; omega
  apply he
  apply c.coarse_upper (C := 8*D+10) (by omega) hn
  linarith only [hc,hs,hb]

end Orchard.RealRows

#print axioms Orchard.RealRows.partition_runs
#print axioms Orchard.RealRows.assemble_runs
#print axioms Orchard.RealRows.upper_of_runs
