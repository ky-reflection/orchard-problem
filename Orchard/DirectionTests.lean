import Orchard.GateAntipode
import Orchard.SweepMirror
import Orchard.SweepReverse
import Orchard.SweepNames
import Orchard.DualSweep
import Orchard.RunPartition

/-!
# A general selection lemma for directional gap tests

The test may use either incident chamber and the line at one endpoint.
The load counts the two possible endpoint failures if both central
triangles are good, with two failures charged otherwise.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (gapCost)

abbrev DirectionTest := Finset Point → Finset Point → Point → Set Point → Prop

def directionLoad (K : DirectionTest) (S A : Finset Point) (p : Point) : ℕ :=
  if Good S A ∧ Good S (flip A p) then
    (((sides S A).erase p).filter fun x => ¬ K S A p (line p x)).card
  else 2

def SymmetricTest (K : DirectionTest) : Prop :=
  ∀ ⦃S A : Finset Point⦄ ⦃p : Point⦄, A ∈ chambers S → p ∈ S →
    ∀ l, K S (S \ A) p l ↔ K S A p l

variable {S A : Finset Point} {p : Point} {i : ℕ}

theorem directionLoad_antipode {K : DirectionTest} (hK : SymmetricTest K)
    (ha : A ∈ chambers S) (hp : p ∈ sides S A) :
    directionLoad K S (S \ A) p = directionLoad K S A p := by
  have hm := sides_subset _ _ hp
  simp only [directionLoad,antipode_flip A hm,good_antipode ha,
    good_antipode (flip_chamber hp),antipode_sides ha,hK ha hm]

theorem positive_directions {K : DirectionTest} (hK : SymmetricTest K) (S : Finset Point) (p : Point) :
    2 * (∑ A ∈ positiveSides S p, directionLoad K S A p) ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), directionLoad K S A p := by
  let X := positiveSides S p
  let Y := X.image fun A => S \ A
  let T := (chambers S).filter (fun A => p ∈ sides S A)
  have ha {A} (h : A ∈ X) : A ∈ chambers S ∧ p ∈ sides S A := mem_filter.mp (mem_filter.mp h).1
  have hi : Set.InjOn (fun A => S \ A) ↑X := by
    intro A hA B hB he
    have he' : S \ (S \ A) = S \ (S \ B) := congrArg (fun Z => S \ Z) he
    rwa [double_antipode (ha hA).1,double_antipode (ha hB).1] at he'
  have hy : Y ⊆ T := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact mem_filter.mpr ⟨antipode_chamber (ha hB).1,antipode_side (ha hB).1 (ha hB).2⟩
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro A hA hY
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
    exact (mem_sdiff.mp (mem_filter.mp hA).2).2 (mem_filter.mp hB).2
  have hu : X ∪ Y ⊆ T := union_subset (filter_subset _ _) hy
  have hh : (∑ A ∈ X ∪ Y, directionLoad K S A p) ≤ ∑ A ∈ T, directionLoad K S A p :=
    sum_le_sum_of_subset hu
  have he : (∑ A ∈ Y, directionLoad K S A p) = ∑ A ∈ X, directionLoad K S A p := by
    rw [show Y = X.image (fun A => S \ A) from rfl,sum_image hi]
    exact sum_congr rfl fun _ h => directionLoad_antipode hK (ha h).1 (ha h).2
  rw [sum_union hd,he,← two_mul] at hh
  exact hh

namespace Sweep

variable (w : Sweep S p) (K : DirectionTest)

def rejections : ℕ := gapCost w.m (fun i => K S (w.A i) p (w.L (i+1)))

private def loss (K : DirectionTest) (S A : Finset Point) (p : Point) (l : Set Point) : ℕ :=
  if ¬ K S A p l then 1 else 0

private theorem sum_right :
    w.rejections K = ∑ i ∈ Finset.range (w.m-1), loss K S (w.A i) p (w.L (i+1)) := by
  rw [rejections,gapCost,card_eq_sum_ones,sum_filter]
  rfl

private theorem sum_left :
    w.reverse.rejections K = ∑ i ∈ Finset.range (w.m-1), loss K S (w.A i) p (w.L i) := by
  rw [sum_right,show w.reverse.m = w.m from rfl]
  apply sum_bij (fun i _ => w.m-2-i)
  · intro i hi
    rw [mem_range] at hi ⊢
    omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨w.m-2-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    change loss K S (w.A (w.m-2-i)) p (w.L (w.m-1-(i+1))) = _
    rw [show w.m-1-(i+1) = w.m-2-i by omega]

private theorem two_ends (hi : i+1 < w.m) :
    loss K S (w.A i) p (w.L (i+1)) + loss K S (w.A i) p (w.L i) ≤ directionLoad K S (w.A i) p := by
  by_cases hg : Good S (w.A i) ∧ Good S (flip (w.A i) p)
  · have hp := (w.wall i hi).2
    have ha := w.line i (by omega)
    have hb := w.line (i+1) hi
    have ht : Patch S (w.A i) 0 := hg.1
    obtain ⟨x,_,hx,he,hx'⟩ := endpoint ht hp ha.1 ha.2 (w.left i hi)
    obtain ⟨y,_,hy,hf,hy'⟩ := endpoint ht hp hb.1 hb.2 (w.right i hi)
    have hne : x ≠ y := by
      intro h
      subst y
      exact w.distinct i (i+1) (by omega) hi (by omega) (he.symm.trans hf)
    let U := (((sides S (w.A i)).erase p).filter fun t => ¬ K S (w.A i) p (Orchard.line p t))
    have h₁ (h : ¬ K S (w.A i) p (w.L i)) : x ∈ U :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hx.pq.symm,hx'⟩,by rwa [he]⟩
    have h₂ (h : ¬ K S (w.A i) p (w.L (i+1))) : y ∈ U :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hy.pq.symm,hy'⟩,by rwa [hf]⟩
    have hU : directionLoad K S (w.A i) p = U.card := by rw [directionLoad,ite_eq_left hg]
    rw [hU,loss,loss]
    split
    · next h =>
        split
        · next h' => exact one_lt_card.mpr ⟨x,h₁ h',y,h₂ h,hne⟩
        · exact card_pos.mpr ⟨y,h₂ h⟩
    · split
      · next h => exact card_pos.mpr ⟨x,h₁ h⟩
      · exact Nat.zero_le _
  · rw [directionLoad,ite_eq_right hg,loss,loss]
    split_ifs <;> decide

private def used (w : Sweep S p) : Finset (Finset Point) :=
  (Finset.range (w.m-1)).image w.A

private theorem used_subset : w.used ⊆ positiveSides S p := by
  intro A ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hi' : i+1 < w.m := by have := mem_range.mp hi; omega
  exact mem_filter.mpr ⟨mem_filter.mpr (w.wall i hi'),w.fixed i hi'⟩

private theorem two_orders :
    w.rejections K + w.reverse.rejections K ≤ ∑ A ∈ w.used, directionLoad K S A p := by
  have hi : Set.InjOn w.A ↑(Finset.range (w.m-1)) := by
    intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact w.inj i j (by omega) (by omega) he
  rw [w.sum_right,w.sum_left,← sum_add_distrib,used,sum_image hi]
  apply sum_le_sum
  intro i hm
  exact w.two_ends K (by have := mem_range.mp hm; omega)

theorem four_directions_spare {T : Finset (Finset Point)} (hs : T ⊆ positiveSides S p)
    (h₁ : ∀ i, i+1 < w.m → w.A i ∉ T) (h₂ : ∀ i, i+1 < w.m → w.mirror.A i ∉ T) :
    w.rejections K + w.reverse.rejections K + (w.mirror.rejections K + w.mirror.reverse.rejections K) +
      (∑ A ∈ T, directionLoad K S A p) ≤
      ∑ A ∈ positiveSides S p, directionLoad K S A p := by
  have hd : Disjoint w.used w.mirror.used := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    have := mem_range.mp hi
    have hj' : j < w.m-1 := mem_range.mp hj
    exact w.disjoint_mirror (by omega) (by omega) he.symm
  have ht : Disjoint (w.used ∪ w.mirror.used) T := by
    apply disjoint_left.mpr
    intro A ha hA
    rcases mem_union.mp ha with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact h₁ i (by have := mem_range.mp hi; omega) hA
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hi' : i < w.m-1 := mem_range.mp hi
      exact h₂ i (by omega) hA
  have hu := Nat.add_le_add (w.two_orders K) (w.mirror.two_orders K)
  apply le_trans (Nat.add_le_add_right hu _)
  rw [← sum_union hd,← sum_union ht]
  exact sum_le_sum_of_subset (union_subset (union_subset w.used_subset w.mirror.used_subset) hs)

theorem four_directions :
    w.rejections K + w.reverse.rejections K + (w.mirror.rejections K + w.mirror.reverse.rejections K) ≤
      ∑ A ∈ positiveSides S p, directionLoad K S A p := by
  simpa only [sum_empty,add_zero] using w.four_directions_spare K
    (empty_subset _) (fun _ _ => notMem_empty _) (fun _ _ => notMem_empty _)

end Sweep

theorem best_direction {K : DirectionTest} (hK : SymmetricTest K) (hp : p ∈ S) :
    ∃ w : Sweep S p, 8*gapCost w.m (fun i => K S (w.A i) p (w.L (i+1))) ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), directionLoad K S A p := by
  obtain ⟨w⟩ := sweep_exists hp
  by_contra hn
  have hf (u : Sweep S p) : ¬ 8*u.rejections K ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), directionLoad K S A p :=
    fun h => hn ⟨u,h⟩
  have := hf w
  have := hf w.reverse
  have := hf w.mirror
  have := hf w.mirror.reverse
  have := w.four_directions K
  have := positive_directions hK S p
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.four_directions_spare
#print axioms Orchard.Dual.Sweep.four_directions
#print axioms Orchard.Dual.best_direction
