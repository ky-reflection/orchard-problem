import research.phase86.HoleClass

/-! Discarding sparse observation classes, with constants for the Raw interface. -/
open Finset
namespace OrchardAudit86.Hole
open scoped Classical
noncomputable section

def pool (T : Finset Pt) (a : Pt) (R : ℕ) :=
  (keys R).filter (fun k => R ≤ 20000000*(source T a R k).card)

def classes (blocked : View → Pt → Prop) (T : Finset Pt) (a : Pt) (R : ℕ) :=
  (pool T a R).filter (fun k => R ≤ 10^24*(target blocked T a R k).card)

variable {blocked : View → Pt → Prop} {T : Finset Pt} {a : Pt} {R : ℕ}
  {S : Finset Pt} {k : Key}

theorem lists_ready (hr : 10^26 ≤ R) (hk : k ∈ classes blocked T a R) :
    64*10^24 ≤ R ∧ R ≤ 10^24 * (source T a R k).card ∧
      R ≤ 10^24 * (target blocked T a R k).card ∧
      ∀ t ∈ source T a R k ∪ target blocked T a R k, |t| ≤ (R:ℤ) := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hk
  have hs := (mem_filter.mp hp).2
  refine ⟨?_,?_,ht,index_range _ _ _ _ _⟩
  · norm_num at hr ⊢
    omega
  · norm_num
    omega

theorem lists_bound (hr : 0 < R) :
    (source T a R k).card ≤ 3*R ∧ (target blocked T a R k).card ≤ 3*R := by
  have hs : (slots R).card ≤ 3*R := by rw [slots_count]; omega
  exact ⟨(card_filter_le _ _).trans hs, (card_filter_le _ _).trans hs⟩

theorem pool_count (hr : 0 < R) (law : AxisLaw T blocked) (hw : Witness T a R S) :
    S.card ≤ ∑ k ∈ pool T a R, (target blocked T a R k).card := by
  let f := fun k => (target blocked T a R k).image (decode k)
  have sub : S ⊆ (pool T a R).biUnion f := by
    intro p hp
    obtain ⟨v,hk,hsize,hidx⟩ := classify hr law hw p hp
    exact mem_biUnion.mpr ⟨key v p,mem_filter.mpr ⟨hk,hsize⟩,
      mem_image.mpr ⟨indexAt v p,hidx,decode_key v p⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem targets_after_pruning (hr : 0 < R)
    (law : AxisLaw T blocked) (hw : Witness T a R S) :
    R^2 ≤ 4*10^20 * ∑ k ∈ classes blocked T a R, (target blocked T a R k).card := by
  let n := fun k => (target blocked T a R k).card
  let P := fun k => R ≤ 10^24 * n k
  let L := (pool T a R).filter fun k => ¬P k
  have hL : L.card ≤ 18*R :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans (keys_count hr))
  have small : 10^24 * ∑ k ∈ L, n k ≤ 18*R^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ L, R := by
        apply sum_le_sum
        intro k hk
        exact (lt_of_not_ge (mem_filter.mp hk).2).le
      _ = L.card * R := by simp
      _ ≤ 18*R*R := Nat.mul_le_mul_right _ hL
      _ = _ := by ring
  have split : (∑ k ∈ classes blocked T a R, n k) + ∑ k ∈ L, n k =
      ∑ k ∈ pool T a R, n k := sum_filter_add_sum_filter_not _ P n
  have lower : R^2 ≤ 2*10^20 * ∑ k ∈ pool T a R, n k :=
    hw.2.1.trans (Nat.mul_le_mul_left _ (pool_count hr law hw))
  change R^2 ≤ 4*10^20 * ∑ k ∈ classes blocked T a R, n k
  norm_num at small lower ⊢
  omega

theorem class_charge (hr : 0 < R) (law : AxisLaw T blocked) (hw : Witness T a R S) :
    R^2 ≤ 12*10^20 * ∑ _k ∈ classes blocked T a R, R := by
  apply le_trans (targets_after_pruning hr law hw)
  have h : (∑ k ∈ classes blocked T a R, (target blocked T a R k).card)
      ≤ ∑ _k ∈ classes blocked T a R, 3*R :=
    sum_le_sum (fun _ _ => (lists_bound hr).2)
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [← mul_sum]
  exact le_of_eq (by ring)

#print axioms lists_ready
#print axioms lists_bound
#print axioms pool_count
#print axioms targets_after_pruning
#print axioms class_charge
end
end OrchardAudit86.Hole
