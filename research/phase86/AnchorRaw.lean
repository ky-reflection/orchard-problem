import research.phase86.AnchorGreedy

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

/-- Two cyclic neighbors in one real chart, allowing a wrapped gap. -/
def Adj (X : Finset ℝ) (u v : ℝ) : Prop :=
  v ∈ X ∧ ((∀ z ∈ X, 0 ≤ (z-u)*(z-v)) ∨ (∀ z ∈ X, (z-u)*(z-v) ≤ 0))

/-- Input before throwing out any parameters. Parameters have been recentered
at the box, absorbing the translation in the four real coefficients. -/
structure Raw (X Z : Finset ℝ) (B : ℕ) where
  R : ℕ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  src : Finset ℤ
  tgt : Finset ℤ
  bpos : 0 < B
  rlow : 64*B ≤ R
  src_size : R ≤ B * src.card
  tgt_size : R ≤ B * tgt.card
  dom : ∀ t ∈ src ∪ tgt, |t| ≤ (R:ℤ)
  det : a*d-b*c ≠ 0
  src_in : ∀ t ∈ src, hom a b c d t ∈ X
  adj : ∀ t ∈ src, Adj X (hom a b c d t) (hom a b c d (t+1)) ∧
                     Adj X (hom a b c d t) (hom a b c d (t-1))
  test : Bracket (tgt.image fun t : ℤ => hom a b c d t) Z

variable {X Z : Finset ℝ} {B : ℕ}

theorem neighbor_gap {u v t δ : ℝ} (hu : Adj X u v) (hv : Adj X u t)
    (opp : (v-u)*(t-u) < 0) (left : δ ≤ |v-u|) (right : δ ≤ |t-u|) :
    ∀ z ∈ X, z ≠ u → δ ≤ |u-z| := by
  have openL : ∀ z ∈ X, 0 ≤ (z-u)*(z-v) := by
    rcases hu.2 with h|h
    · exact h
    · exfalso
      nlinarith only [h t hv.1,opp,sq_nonneg (t-u)]
  have openR : ∀ z ∈ X, 0 ≤ (z-u)*(z-t) := by
    rcases hv.2 with h|h
    · exact h
    · exfalso
      nlinarith only [h v hu.1,opp,sq_nonneg (v-u)]
  intro z hz ne
  by_contra! e
  have r := openR z hz
  have l := openL z hz
  rcases ne.lt_or_gt with h|h
  · have l' : z ≤ v := by
      by_contra! b
      exact l.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr b))
    have r' : z ≤ t := by
      by_contra! b
      exact r.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr b))
    have hx : u < v := by
      by_contra! b
      rw [abs_of_nonpos (sub_nonpos.mpr b)] at left
      linarith [(abs_lt.mp e).2]
    have ht : u < t := by
      by_contra! b
      rw [abs_of_nonpos (sub_nonpos.mpr b)] at right
      linarith [(abs_lt.mp e).2]
    exact opp.not_ge (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr ht.le))
  · have l' : v ≤ z := by
      by_contra! b
      exact l.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr b))
    have r' : t ≤ z := by
      by_contra! b
      exact r.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr b))
    have hx : v < u := by
      by_contra! b
      rw [abs_of_nonneg (sub_nonneg.mpr b)] at left
      linarith [(abs_lt.mp e).1]
    have ht : t < u := by
      by_contra! b
      rw [abs_of_nonneg (sub_nonneg.mpr b)] at right
      linarith [(abs_lt.mp e).1]
    exact opp.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr ht.le))

theorem opposite (a b c d t : ℝ) (det : a*d-b*c ≠ 0)
    (away : |c| < |c*t+d|) :
    (hom a b c d (t+1) - hom a b c d t) * (hom a b c d (t-1) - hom a b c d t) < 0 := by
  have pp := sq_lt_sq.mpr away
  have h : 0 < (c*(t+1)+d)*(c*(t-1)+d) := by nlinarith only [pp]
  have n₁ : c*(t+1)+d ≠ 0 := left_ne_zero_of_mul (ne_of_gt h)
  have n₂ : c*(t-1)+d ≠ 0 := right_ne_zero_of_mul (ne_of_gt h)
  have n : c*t+d ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) away)
  have f := hom_diff a b c d (t+1) t n₁ n
  have g := hom_diff a b c d (t-1) t n₂ n
  let L := hom a b c d (t+1) - hom a b c d t
  let R := hom a b c d (t-1) - hom a b c d t
  have neg : L*R*((c*(t+1)+d)*(c*(t-1)+d) * (c*t+d)^2) < 0 := by
    calc
      _ = (L*((c*(t+1)+d)*(c*t+d))) * (R*((c*(t-1)+d)*(c*t+d))) := by ring
      _ = -(a*d-b*c)^2 := by unfold L R; rw [f,g]; ring
      _ < 0 := neg_neg_of_pos (sq_pos_of_ne_zero det)
  exact neg_of_mul_neg_left neg (mul_nonneg h.le (sq_nonneg _))

def good (c d : ℝ) (R B : ℕ) (t : ℤ) : Prop :=
  |c| * (R:ℝ) ≤ 16*(B:ℝ)*|c*t+d|

theorem crop_size (c d : ℝ) (R B : ℕ) (hp : 0 < B) (hr : 64*B ≤ R)
    (s : Finset ℤ) (size : R ≤ B*s.card) :
    R ≤ 2*B*(s.filter (good c d R B)).card := by
  let bad := s.filter fun t => ¬good c d R B t
  have hB : (0:ℝ) < B := by exact_mod_cast hp
  have bound : 2*B*bad.card ≤ R := by
    rcases bad.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,hmin⟩ := exists_min_image bad id h
    obtain ⟨b,hb,hmax⟩ := exists_max_image bad id h
    have ma : 16*(B:ℝ)*|c*a+d| < |c| *R := lt_of_not_ge (mem_filter.mp ha).2
    have mb : 16*(B:ℝ)*|c*b+d| < |c| *R := lt_of_not_ge (mem_filter.mp hb).2
    have hc : 0 < |c| := by
      by_contra! hu
      exact ma.not_ge ((mul_nonpos_of_nonpos_of_nonneg hu (Nat.cast_nonneg _)).trans
        (by positivity))
    have dst : 16*(B:ℝ)*((b:ℝ)-a) < 2*R := by
      apply lt_of_mul_lt_mul_left _ hc.le
      have hf : |c| *((b:ℝ)-a) ≤ |c*b+d|+|c*a+d| := by
        calc
          _ ≤ |c| *|(b:ℝ)-a| := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
          _ = |(c*b+d)-(c*a+d)| := by rw [← abs_mul]; congr 1; ring
          _ ≤ _ := abs_sub _ _
      linarith only [ma,mb,mul_le_mul_of_nonneg_left hf hB.le]
    have sub : bad ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨hmin x hx,hmax x hx⟩
    have le := card_le_card sub
    rw [Int.card_Icc] at le
    have ab : a ≤ b := hmin b hb
    have cap : (bad.card:ℤ) ≤ b+1-a := by omega
    have cap' : (bad.card:ℝ) ≤ (b:ℝ)+1-a := by exact_mod_cast cap
    have r' : 64*(B:ℝ) ≤ R := by exact_mod_cast hr
    suffices 2*(B:ℝ)*bad.card ≤ R by exact_mod_cast this
    linarith only [r',dst,mul_le_mul_of_nonneg_left cap' hB.le,hB]
  have sp : (s.filter (good c d R B)).card + bad.card = s.card := card_filter_add_card_filter_not _
  rw [← sp] at size
  nlinarith only [size,bound]

#print axioms neighbor_gap
#print axioms opposite
#print axioms crop_size

end
end OrchardAudit86.Anchor
