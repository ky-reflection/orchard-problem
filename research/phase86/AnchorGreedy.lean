import research.phase86.AnchorPacket

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {X Z : Finset ℝ} {B C : ℕ}

theorem choose_blocks (I : Finset ι) (F : ι → Finset ℤ) (r : ι → ℕ) (D : ℕ)
    (hit : ∀ i ∈ I, (F i).Nonempty)
    (cost : ∀ i ∈ I, ∀ J ⊆ I, (∀ j ∈ J, r j ≤ r i ∧ ¬ Disjoint (F i) (F j)) →
      (∑ j ∈ J, r j) ≤ D * r i) :
    ∃ T ⊆ I, (T : Set ι).PairwiseDisjoint F ∧
      (∑ i ∈ I, r i) ≤ D * ∑ i ∈ T, r i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image I r h
    let J := I.filter fun j => Disjoint (F i) (F j)
    have hJ : J ⊆ I := filter_subset _ _
    have hn : i ∉ J := by
      intro m
      obtain ⟨x,hx⟩ := hit i hi
      exact disjoint_left.mp (mem_filter.mp m).2 hx hx
    obtain ⟨T,hT,ds,lt⟩ := ih J ⟨hJ,fun q => hn (q hi)⟩
      (fun j hj => hit j (hJ hj))
      (fun j hj L hL => cost j (hJ hj) L (hL.trans hJ))
    have ti := hT.trans hJ
    refine ⟨insert i T,insert_subset hi ti,?_,?_⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · exact (ne rfl).elim
      · exact (mem_filter.mp (hT hyy)).2
      · exact Disjoint.symm (mem_filter.mp (hT hxx)).2
      · exact ds hxx hyy ne
    · have rest := cost i hi (I.filter fun j => ¬Disjoint (F i) (F j))
        (filter_subset _ _) (fun j hj => ⟨hmax j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      rw [sum_insert (fun h => hn (hT h)),mul_add,← sum_filter_add_sum_filter_not I
        (fun j => Disjoint (F i) (F j)) r,add_comm (D*r i)]
      exact Nat.add_le_add lt rest

theorem count_sources (I : Finset ι) (S : ι → Finset ℝ)
    (load : ∀ x : ℝ, (I.filter fun i => x ∈ S i).card ≤ 6) :
    ∑ i ∈ I, (S i).card ≤ 6*(I.biUnion S).card := by
  let Y := I.biUnion S
  calc
    _ = ∑ i ∈ I, ∑ x ∈ Y, if x ∈ S i then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i hi
      have h : Y.filter (fun x => x ∈ S i) = S i := by
        ext x
        exact ⟨fun z => (mem_filter.mp z).2,fun z =>
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,z⟩,z⟩⟩
      rw [sum_boole,h,Nat.cast_id]
    _ ≤ _ := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
      simpa [Y,mul_comm] using sum_le_sum (s := Y) (fun x _ => load x)

def overlapCost (B C K : ℕ) := B*6*(2*(6*C+2^K)+2)

theorem cluster_bound (I : Finset ι) (P : ι → Packet X Z B C)
    (load : ∀ x : ℝ, (I.filter fun i => x ∈ (P i).src).card ≤ 6)
    {s : ℝ} (hs : 0 < s) (scale : ∀ i ∈ I, s ≤ (P i).d ∧ (P i).d ≤ 2*s)
    (K : ℕ) (i : ι) (hi : i ∈ I)
    (J : Finset ι) (sub : J ⊆ I)
    (touch : ∀ j ∈ J, (P j).R ≤ (P i).R ∧
      ¬Disjoint (bins (s*2^K) (P i).marks) (bins (s*2^K) (P j).marks)) :
    ∑ j ∈ J, (P j).R ≤ overlapCost B C K * (P i).R := by
  let Y := J.biUnion fun j => (P j).src
  let L := 6*C+2^K
  have rad (x : ℝ) (hx : x ∈ Y) : |x-(P i).ctr| ≤ (L:ℝ)*(P i).R*s := by
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    exact paid_near (P i) hs (scale i hi).2 (P j) (scale j (sub hj)).2
      (touch j hj).1 (touch j hj).2 x hxj
  have sep (x : ℝ) (hx : x ∈ Y) (y : ℝ) (hy : y ∈ Y) (ne : x ≠ y) : s ≤ |x-y| := by
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,yl⟩ := mem_biUnion.mp hy
    exact (scale j (sub hj)).1.trans ((P j).sep_src x xj y ((P l).src_in yl) ne)
  have bd : Y.card ≤ (2*L+2)*(P i).R := by
    have d := bins_bound hs (by positivity : 0 ≤ 2*(L:ℝ)*(P i).R*s) Y
      (fun x hx y hy => by linarith [(abs_le.mp (rad x hx)).2,(abs_le.mp (rad y hy)).1])
    rw [bins_inj hs sep] at d
    have hp : (1:ℝ) ≤ (P i).R := by exact_mod_cast packet_pos (P i)
    suffices (Y.card:ℝ) ≤ (2*(L:ℝ)+2)*(P i).R by exact_mod_cast this
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right hp hs.le]) hs
  have cnt := count_sources J (fun j => (P j).src)
    (fun x => (card_le_card (filter_subset_filter _ sub)).trans (load x))
  calc
    _ ≤ ∑ j ∈ J, B * (P j).src.card := sum_le_sum fun j _ => (P j).src_size
    _ ≤ B*(6*((2*L+2)*(P i).R)) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (cnt.trans (Nat.mul_le_mul_left 6 bd))
    _ = _ := by unfold overlapCost L; ring

def layerCost (B C K : ℕ) := overlapCost B C K * (4*B) * 2

theorem layer_bound (I : Finset ι) (P : ι → Packet X Z B C)
    (load : ∀ x : ℝ, (I.filter fun i => x ∈ (P i).src).card ≤ 6)
    (δ : ℝ) (pos : 0 < δ) (i : ℕ)
    (scale : ∀ j ∈ I, δ*2^i ≤ (P j).d ∧ (P j).d ≤ 2*(δ*2^i))
    (K : ℕ) (hk : 64*B*C ≤ 2^K) :
    ∑ j ∈ I, (P j).R ≤ layerCost B C K *
      ∑ l ∈ range K, (forks (occupied (bins δ Z) (i+l))).card := by
  let s := δ*2^i
  have hs : 0 < s := by unfold s; positivity
  let F := fun j => bins (s*2^K) (P j).marks
  let V := fun j => bins s (P j).marks
  have hit (j : ι) (hj : j ∈ I) : (F j).Nonempty := by
    have q := packet_fine (P j) hs (scale j hj).1
    have r := packet_pos (P j)
    have ne : (P j).marks.Nonempty := by
      by_contra! hn
      simp [hn,bins] at q
      omega
    exact ne.image _
  obtain ⟨T,hT,disj,card⟩ := choose_blocks I F (fun j => (P j).R)
    (overlapCost B C K) hit (cluster_bound I P load hs scale K)
  have fork := representative_forks (bins δ Z) i K T V
    (fun j _ => by rw [ascend]; exact image_mono _ (P j).mark_in)
    (fun j hj => packet_small (P j) hs (scale j (hT hj)).1 (scale j (hT hj)).2 hk)
    (fun l hl j hj t ht ne => by
      apply coarse_disjoint (K := K) _ (mem_range.mp hl)
      unfold V
      rw [ascend,ascend]
      exact disj hj ht ne)
  have val : ∑ j ∈ T, (P j).R ≤ (4*B)*∑ j ∈ T, (V j).card := by
    rw [mul_sum]
    exact sum_le_sum (fun j hj => packet_fine (P j) hs (scale j (hT hj)).1)
  exact card.trans ((Nat.mul_le_mul_left _ (val.trans (Nat.mul_le_mul_left _ fork))).trans_eq
    (by unfold layerCost; ring))

theorem all_scales (I : Finset ι) (P : ι → Packet X Z B C)
    (load : ∀ x : ℝ, (I.filter fun i => x ∈ (P i).src).card ≤ 6)
    (K : ℕ) (hk : 64*B*C ≤ 2^K) :
    ∑ i ∈ I, (P i).R ≤ layerCost B C K * K * Z.card := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨i,_,hi⟩ := exists_min_image I (fun i => (P i).d) hn
  let δ := (P i).d
  have hp : 0 < δ := (P i).dpos
  have ex (j : ι) : ∃ l : ℕ, j ∈ I → δ*2^l ≤ (P j).d ∧ (P j).d ≤ 2*(δ*2^l) := by
    by_cases hj : j ∈ I
    · have h : 1 ≤ (P j).d / δ := (le_div_iff₀ hp).mpr (by simpa using hi j hj)
      obtain ⟨l,hl,hu⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
      rw [pow_succ] at hu
      exact ⟨l,fun _ => ⟨by linarith [(le_div_iff₀ hp).mp hl],
        by linarith [(div_lt_iff₀ hp).mp hu]⟩⟩
    · exact ⟨0,fun m => (hj m).elim⟩
  choose k hk' using ex
  obtain ⟨j,_,hj⟩ := exists_max_image I k hn
  let N := k j+1
  have h := sum_fiberwise_of_maps_to (s := I) (t := range N) (g := k)
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (hj t ht))) (fun t => (P t).R)
  rw [← h]
  calc
    _ ≤ ∑ l ∈ range N, layerCost B C K *
         ∑ m ∈ range K, (forks (occupied (bins δ Z) (l+m))).card := by
      apply sum_le_sum
      intro l _
      refine layer_bound _ P (fun x => ?_) δ hp l (fun u hu => ?_) K hk
      · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (load x)
      · obtain ⟨hu',rfl⟩ := mem_filter.mp hu
        exact hk' u hu'
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact Nat.mul_le_mul_left _ ((window_budget (bins δ Z) N K).trans
        (Nat.mul_le_mul_left K card_image_le))

#print axioms all_scales
#print axioms choose_blocks
#print axioms count_sources
#print axioms cluster_bound
#print axioms layer_bound

end
end OrchardAudit86.Anchor
