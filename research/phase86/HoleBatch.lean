import research.phase86.HoleCount
/-! Section 3.2 for one entire AP group. From actual centers in an
arbitrary finite integer chart to dense source/target classes. -/

open Finset
namespace OrchardAudit86.Hole
open scoped Classical
noncomputable section

abbrev Idx := Pt × Key
def pointAt (i : Idx) (t : ℤ) : Pt := decode i.2 t + i.1
def indices (blocked : View → Pt → Prop) (T B : Finset Pt) (r : Pt → ℕ) : Finset Idx :=
  B.biUnion (fun a => (classes blocked T a (r a)).image (Prod.mk a))

variable {T A B : Finset Pt} {blocked : View → Pt → Prop}
  {i : Idx} {r : Pt → ℕ} {t : ℤ}

theorem mem_indices :
    i ∈ indices blocked T B r ↔ i.1 ∈ B ∧ i.2 ∈ classes blocked T i.1 (r i.1) := by
  constructor
  · intro hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact ⟨ha,hk⟩
  · rintro ⟨ha,hk⟩
    exact mem_biUnion.mpr ⟨i.1,ha,mem_image.mpr ⟨i.2,hk,rfl⟩⟩

theorem source_info {R : ℕ} (ht : t ∈ source T i.1 R i.2) :
    pointAt i t ∈ boxAt i.1 R ∧ pointAt i t ∈ T ∧
    anchor i.2.1 (pointAt i t - i.1) = i.2.2 ∧
    indexAt i.2.1 (pointAt i t - i.1) = t := by
  obtain ⟨hb,hm⟩ := mem_inter.mp (mem_filter.mp ht).2
  refine ⟨mem_image_of_mem _ hb,mem_centered.mp hm,?_⟩
  rw [pointAt,add_sub_cancel_right]
  exact read_key _ _

theorem target_info {R : ℕ} (ht : t ∈ target blocked T i.1 R i.2) :
    pointAt i t ∈ boxAt i.1 R ∧ pointAt i t ∉ T ∧
    blocked i.2.1 (pointAt i t) ∧ Supported T i.2.1 (pointAt i t) ∧
    anchor i.2.1 (pointAt i t - i.1) = i.2.2 ∧
    indexAt i.2.1 (pointAt i t - i.1) = t := by
  obtain ⟨hm,hb,hs⟩ := (mem_filter.mp ht).2
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hm
  refine ⟨mem_image_of_mem _ hx,fun h => hn (mem_centered.mpr h),hb,hs,?_⟩
  rw [pointAt,add_sub_cancel_right]
  exact read_key _ _

theorem source_load (T : Finset Pt) (blocked : View → Pt → Prop)
    (disj : (B : Set Pt).PairwiseDisjoint (fun a => boxAt a (r a))) (q : Pt) :
    ((indices blocked T B r).filter fun i =>
      ∃ t ∈ source T i.1 (r i.1) i.2, pointAt i t = q).card ≤ 6 := by
  rw [← views_size]
  apply card_le_card_of_injOn (fun i : Idx => i.2.1)
  · exact fun _ _ => mem_views _
  intro i hi j hj hview
  obtain ⟨hi',u,hu,he⟩ := mem_filter.mp hi
  obtain ⟨hj',v,hv,hf⟩ := mem_filter.mp hj
  have h1 := source_info (i := i) hu
  have h2 := source_info (i := j) hv
  rw [he] at h1
  rw [hf] at h2
  have heq : i.1 = j.1 := by
    by_contra hne
    exact disjoint_left.mp (disj (mem_indices.mp hi').1 (mem_indices.mp hj').1 hne) h1.1 h2.1
  change i.2.1 = j.2.1 at hview
  apply Prod.ext heq
  apply Prod.ext hview
  rw [← h1.2.2.1, ← h2.2.2.1, heq, hview]

theorem sum_indices (T B : Finset Pt) (r : Pt → ℕ) (blocked : View → Pt → Prop) :
    (∑ i ∈ indices blocked T B r, r i.1) =
      ∑ a ∈ B, ∑ _k ∈ classes blocked T a (r a), r a := by
  have h : (B : Set Pt).PairwiseDisjoint
      (fun a => (classes blocked T a (r a)).image (Prod.mk a)) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro i h1 h2
    obtain ⟨k,_,rfl⟩ := mem_image.mp h1
    obtain ⟨l,_,he⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj he.symm).1
  rw [indices, sum_biUnion h]
  apply sum_congr rfl
  intro a _
  rw [sum_image (fun _ _ _ _ eq => (Prod.mk.inj eq).2)]

theorem charge_batch {S : Pt → Finset Pt}
    (law : AxisLaw T blocked) (hc : A.card ≤ 25 * ∑ a ∈ B, (r a)^2)
    (hw : ∀ a ∈ B, 0 < r a ∧ Witness T a (r a) (S a)) :
    A.card ≤ 300*10^20 * ∑ i ∈ indices blocked T B r, r i.1 := by
  have hs := sum_le_sum (s := B) (fun a ha =>
    class_charge (hw a ha).1 law (hw a ha).2)
  rw [← mul_sum,← sum_indices] at hs
  exact hc.trans ((Nat.mul_le_mul_left 25 hs).trans_eq (by ring))

/-- Finite group-to-classes reduction. There are no assumptions on the
selection of boxes, holes, good classes, their masses, or the source load. -/
theorem group_classes (T A : Finset Pt) (h : ℕ) (blocked : View → Pt → Prop)
    (hh : 10^26 ≤ h) (ha : ∀ a ∈ A, boxAt a h ⊆ T) (law : AxisLaw T blocked) :
    ∃ (B : Finset Pt) (r : Pt → ℕ), B ⊆ A ∧
      (B : Set Pt).PairwiseDisjoint (fun a => boxAt a (r a)) ∧
      (∀ a ∈ B, h < r a) ∧
      A.card ≤ 300*10^20 * ∑ i ∈ indices blocked T B r, r i.1 ∧
      (∀ q : Pt, ((indices blocked T B r).filter fun i =>
        ∃ t ∈ source T i.1 (r i.1) i.2, pointAt i t = q).card ≤ 6) ∧
      ∀ i ∈ indices blocked T B r, 64*10^24 ≤ r i.1 ∧
        r i.1 ≤ 10^24 * (source T i.1 (r i.1) i.2).card ∧
        r i.1 ≤ 10^24 * (target blocked T i.1 (r i.1) i.2).card ∧
        ∀ t ∈ source T i.1 (r i.1) i.2 ∪ target blocked T i.1 (r i.1) i.2,
          |t| ≤ (r i.1:ℤ) := by
  have hmin : 10^23 ≤ h := (by norm_num : (10:ℕ)^23 ≤ 10^26).trans hh
  obtain ⟨B,r,S,hsub,hd,_,hc,hw⟩ := adaptive_cover T A h hmin ha
  refine ⟨B,r,hsub,hd,fun a ha' => (hw a ha').1,?_,source_load T blocked hd,?_⟩
  · exact charge_batch (S := S) law hc fun a hx =>
      ⟨Nat.zero_lt_of_lt (hw a hx).1,(hw a hx).2.2.2⟩
  intro i hi
  obtain ⟨hb,hk⟩ := mem_indices.mp hi
  exact lists_ready (hh.trans (hw _ hb).1.le) hk

#print axioms mem_indices
#print axioms source_info
#print axioms target_info
#print axioms source_load
#print axioms sum_indices
#print axioms charge_batch
#print axioms group_classes
end
end OrchardAudit86.Hole
