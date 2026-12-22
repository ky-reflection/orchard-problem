import research.translation.PCover
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {g h : Rechart} {t J K : ℕ}

def joinSet (S : Finset Point) (O P : Homogeneous) :=
  S.filter fun x => det O P (lift x) = 0

theorem join_bound (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (hj : 4 ≤ J) (hd : 4*defects S ≤ J^2) : (joinSet S O P).card ≤ J := by
  by_contra! big
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp (lt_trans (by omega : 1 < J) big)
  let A := line x y
  have a : IsLine A := ⟨x,y,n,rfl⟩
  have e : joinSet S O P ⊆ pointsOn S A := by
    intro z hz
    obtain ⟨s,h⟩ := mem_filter.mp hz
    exact mem_pointsOn.mpr ⟨s,(dl _ _ _).mp (third (lifts n)
      (jv (ProjectiveCubic.independent_of_ne o p ne))
      ((jd _ _ _).trans (mem_filter.mp hx).2)
      ((jd _ _ _).trans (mem_filter.mp hy).2) ((jd _ _ _).trans h))⟩
  have l := big.trans_le (card_le_card e)
  have b := card_le_card (offDiag_subset_defect (S := S) a (by omega))
  rw [offDiag_card,card_defectPairs,← Nat.mul_sub_one] at b
  have k := Nat.mul_le_mul l.le (show J ≤ (pointsOn S A).card-1 by omega)
  rw [sq] at hd
  have := Nat.mul_pos (show 0 < J by omega) (show 0 < J by omega)
  omega

structure Limits (S : Finset Point) (t K J : ℕ) : Prop where
  pos : 0 < t
  num : S.card ≤ K*t
  side : (4*t+1)^5000 ≤ S.card^2502
  dense : S.card^9745 * (K^6)^10000 ≤ (J^4)^10000
  large : 4 ≤ J
  cost : 4*defects S ≤ J^2

def cut (S : Finset Point) (t : ℕ) (G : Homogeneous → Rechart) (O P : Homogeneous) :=
  if O = P then ∅ else joinSet S O P ∪ (active S t (G O) ∩ active S t (G P))

variable {G : Homogeneous → Rechart}

theorem cut_bound (r : Limits S t K J) (no : ¬ BigGrid S)
    (o : Normal O) (p : Normal P) (a : Pole S O (G O)) (b : Pole S P (G P)) :
    (cut S t G O P).card ≤ 2*J := by
  unfold cut
  split
  · simp
  rename_i ne
  let W := joinSet S O P
  let U := (active S t (G O) ∩ active S t (G P)) \ W
  have su : U ⊆ active S t (G O) := sdiff_subset.trans inter_subset_left
  have sv : U ⊆ active S t (G P) := sdiff_subset.trans inter_subset_right
  have s : U ⊆ S := su.trans (filter_subset _ _)
  have away (x) (hx : x ∈ U) : det (G O).infinity (G P).infinity (lift x) ≠ 0 := by
    obtain ⟨i,ni,ei⟩ := a.scale
    obtain ⟨j,nj,ej⟩ := b.scale
    have k : det O P (lift x) ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨s hx,e⟩)
    rw [ei,ej,ProjectiveCubic.det_scale_left,det_flip O,ProjectiveCubic.det_scale_left,
      det_flip P O]
    exact mul_ne_zero ni (neg_ne_zero.mpr (mul_ne_zero nj (neg_ne_zero.mpr k)))
  have ub : U.card ≤ J := by
    by_contra! bad
    obtain ⟨m,mk,am⟩ := ap r.pos (G O) S
    obtain ⟨n,nk,an⟩ := ap r.pos (G P) S
    exact no (big_grid (APcover.overlap (APmono am su) (APmono an sv) s away
      (by rw [card_range]; exact Nat.le_of_mul_le_mul_right (mk.trans r.num) r.pos)
      (by rw [card_range]; exact Nat.le_of_mul_le_mul_right (nk.trans r.num) r.pos)
      (Nat.zero_lt_of_lt bad) r.side
      (r.dense.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left bad.le _) _))))
  have le : W.card ≤ J := join_bound o p ne r.large r.cost
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add le ub)
  apply le_trans _ (card_union_le W U)
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with xw|xv
  · exact mem_union_left _ xw
  exact mem_union.mpr (or_iff_not_imp_left.mpr fun e => mem_sdiff.mpr ⟨xv,e⟩)

def excluded (S : Finset Point) (t : ℕ) (G : Homogeneous → Rechart) (H : Finset Homogeneous) :=
  H.biUnion fun O => H.biUnion (cut S t G O)

theorem excluded_bound (r : Limits S t K J) (no : ¬ BigGrid S)
    {H : Finset Homogeneous} (v : ∀ O ∈ H, Normal O ∧ Pole S O (G O)) :
    (excluded S t G H).card ≤ H.card * (H.card * (2*J)) := by
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro O ho
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro P hp
  exact cut_bound r no (v O ho).1 (v P hp).1 (v O ho).2 (v P hp).2

end Orchard.RealRows.TheoremC.Pencil
