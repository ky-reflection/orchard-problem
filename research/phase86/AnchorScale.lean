import research.phase86.Core
import research.phase86.Geometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

def cell (s x : ℝ) : ℤ := ⌊x / s⌋
def bins (s : ℝ) (X : Finset ℝ) : Finset ℤ := X.image (cell s)

theorem ascend (s : ℝ) (X : Finset ℝ) (k : ℕ) :
    occupied (bins s X) k = bins (s * 2^k) X := by
  induction k with
  | zero => simp [occupied]
  | succ k ih =>
    rw [occupied, ih]
    unfold bins
    rw [image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,cell,up,pow_succ,← mul_assoc]
    have e := Int.floor_div_natCast (x / (s * 2^k)) 2
    norm_num at e
    rw [← e,div_div]

theorem cell_mono {s : ℝ} (hs : 0 < s) : Monotone (cell s) := by
  exact fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h hs.le)

theorem same_cell {s x y : ℝ} (hs : 0 < s) (h : cell s x = cell s y) :
    |x-y| < s := by
  have aux (p : ℝ) : (cell s p : ℝ) * s ≤ p ∧ p < ((cell s p : ℝ)+1)*s :=
    ⟨(le_div_iff₀ hs).mp (Int.floor_le _),(div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)⟩
  have hx := aux x
  have hy := aux y
  rw [h] at hx
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem bins_inj {s : ℝ} {X : Finset ℝ} (hs : 0 < s)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → s ≤ |x-y|) :
    (bins s X).card = X.card :=
  card_image_iff.mpr fun x hx y hy eq =>
    by_contra fun h => (sep x hx y hy h).not_gt (same_cell hs eq)

theorem bins_bound {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D) (X : Finset ℝ)
    (diam : ∀ x ∈ X, ∀ y ∈ X, x-y ≤ D) :
    ((bins s X).card : ℝ) * s ≤ D + 2*s := by
  rcases X.eq_empty_or_nonempty with he|hne
  · simp [he,bins]; linarith
  obtain ⟨a,ha,hmin⟩ := exists_min_image X id hne
  obtain ⟨b,hb,hmax⟩ := exists_max_image X id hne
  have sub : bins s X ⊆ Icc (cell s a) (cell s b) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨cell_mono hs (hmin x hx),cell_mono hs (hmax x hx)⟩
  have h := card_le_card sub
  rw [Int.card_Icc] at h
  have ord : cell s a ≤ cell s b := cell_mono hs (hmax a ha)
  have l : ((bins s X).card : ℤ) ≤ cell s b + 1 - cell s a := by omega
  have lr : ((bins s X).card : ℝ) ≤ (cell s b : ℝ) + 1 - cell s a := by exact_mod_cast l
  have xa : a < ((cell s a : ℝ)+1)*s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
  have xb : (cell s b : ℝ)*s ≤ b := (le_div_iff₀ hs).mp (Int.floor_le _)
  linarith [diam b hb a ha,mul_le_mul_of_nonneg_right lr hs.le]

def Bracket (T Z : Finset ℝ) : Prop :=
  ∀ a b : ℝ, 2 < (T.filter fun t => a ≤ t ∧ t ≤ b).card →
    ∃ z ∈ Z, a ≤ z ∧ z ≤ b

theorem bracket_mono {T Z T' : Finset ℝ} (h : Bracket T Z) (sub : T' ⊆ T) :
    Bracket T' Z := by
  intro a b h'
  exact h a b (lt_of_lt_of_le h' (card_le_card (filter_subset_filter _ sub)))

theorem many_bins {T Z : Finset ℝ} {s : ℝ} (hs : 0 < s) (br : Bracket T Z)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → s ≤ |x-y|) :
    T.card ≤ 3*(bins s Z).card + 2 := by
  let M := bins s Z
  let rank (x : ℝ) := (M.filter fun t => t < cell s x).card
  let S := T.filter fun x => cell s x ∉ M
  have occ : (T.filter fun x => cell s x ∈ M).card ≤ M.card := by
    apply card_le_card_of_injOn (cell s)
    · intro x hx; exact (mem_filter.mp hx).2
    intro x hx y hy eq
    exact by_contra fun h =>
      (sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h).not_gt (same_cell hs eq)
  have bound (i : ℕ) : (S.filter fun x => rank x = i).card ≤ 2 := by
    by_contra! hn
    let U := S.filter fun x => rank x = i
    have ne : U.Nonempty := card_pos.mp (by exact lt_trans (by decide : 0 < 2) hn)
    obtain ⟨a,ha,hmin⟩ := exists_min_image U id ne
    obtain ⟨b,hb,hmax⟩ := exists_max_image U id ne
    have sub : U ⊆ T.filter fun t => a ≤ t ∧ t ≤ b := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hmin x hx,hmax x hx⟩
    obtain ⟨z,hz,haz,hzb⟩ := br a b (lt_of_lt_of_le hn (card_le_card sub))
    have hzM : cell s z ∈ M := mem_image_of_mem _ hz
    have hlt : cell s z < cell s b :=
      lt_of_le_of_ne (cell_mono hs hzb) fun e =>
        (mem_filter.mp (mem_filter.mp hb).1).2 (e ▸ hzM)
    have hle := cell_mono hs haz
    have hr : rank a < rank b := by
      apply card_lt_card
      refine ⟨?_,?_⟩
      · intro k hk
        exact mem_filter.mpr ⟨(mem_filter.mp hk).1,
          lt_trans (lt_of_lt_of_le (mem_filter.mp hk).2 hle) hlt⟩
      · intro c
        exact hle.not_gt (mem_filter.mp (c (mem_filter.mpr ⟨hzM,hlt⟩))).2
    exact hr.ne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have total : S.card ≤ (M.card+1)*2 := by
    have h := sum_fiberwise_of_maps_to (s := S) (t := range (M.card+1)) (g := rank)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))) (fun _ => (1 : ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at h
    rw [← h]
    simpa using sum_le_sum (s := range (M.card+1)) (fun i _ => bound i)
  have split : (T.filter fun x => cell s x ∈ M).card + S.card = T.card :=
    card_filter_add_card_filter_not _
  change T.card ≤ 3*M.card + 2
  omega

#print axioms ascend
#print axioms cell_mono
#print axioms same_cell
#print axioms bins_inj
#print axioms bins_bound
#print axioms bracket_mono
#print axioms many_bins

end
end OrchardAudit86.Anchor
