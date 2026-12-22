import research.translation.GapCoset

/-! The first gap above the complete cosets. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Rigidity
open ProjectiveCubic
variable {S : Finset Point} {C : Curve} {o : Pt C}

-- Exactly one missing smooth projective point, possibly at infinity.
def OneHole (S : Finset Point) (C : Curve) (o : Pt C) : Prop :=
  letI := asGroup o (medial C)
  smoothSet S C.F = S ∧ ∃ B : Finset (Pt C), CompletionClosed (star o o) B ∧
    S.image (label o) ⊆ B ∧ (B \ S.image (label o)).card = 1

private theorem reduce_edits {a e r n d : ℤ}
    (hn : 50000 ≤ n) (hs : n = a+e) (hd : 2*d ≤ 3*n)
    (he : 0 ≤ e) (he' : e ≤ 450) (hr : 0 ≤ r) (hr' : r ≤ 300)
    (hp : r*(a-r-12) + 2*e*(a-3*r-e-18) ≤ 2*(d-n+3)) :
    e = 0 ∧ (r = 0 ∨ r = 1 ∧ 3*n ≤ 2*d+19) := by
  have h₁ := mul_nonneg hr (show 0 ≤ a-r-12-(n-762) by omega)
  have h₂ := mul_nonneg he (show 0 ≤ a-3*r-e-18-(n-1818) by omega)
  have h₃ := mul_nonneg hr (show 0 ≤ n-762 by omega)
  have heq : e = 0 := by
    by_contra! h
    have := mul_nonneg (show 0 ≤ e-1 by omega) (show 0 ≤ n-1818 by omega)
    linarith only [this,h₁,h₂,h₃,hp,hn,hd]
  subst e
  have hle : r ≤ 1 := by
    by_contra! h
    have := mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ n-762 by omega)
    linarith only [this,h₁,hp,hn,hd]
  refine ⟨rfl,?_⟩
  by_cases h : r = 0
  · exact .inl h
  have he : r = 1 := by omega
  exact .inr ⟨he,by subst r; linarith only [hs,hp]⟩

theorem first_interval (hn : 50000 ≤ S.card) (hd : 2*defects S ≤ 3*S.card) :
    ∃ C : Curve, ∃ o : Pt C, Complete S C o ∨
      (OneHole S C o ∧ 3*S.card ≤ 2*defects S + 19) := by
  obtain ⟨C,ho⟩ := gap_geometry hn hd
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  let _ := asGroup o (medial C)
  let W := smoothSet S C.F
  let A := W.image (label o)
  have hm : GroupModel W (star o o) (label o) := group_model o (medial C) S
  have hw : W ⊆ S := smoothSet_subset _ _
  have ht := card_sdiff_add_card_eq_card hw
  have ha : A.card = W.card := hm.card_labels
  change (S \ W).card ≤ 200 at ho
  obtain ⟨B,hc,he,hr⟩ := near_coset (by omega : 49800 ≤ A.card)
    (few_missing hm hw hn hd ho)
  have hp := penalty hm hw (exterior_control o (medial C) S) hc
    (twice_le_four o (medial C) B) (flexes_le_three o (medial C) B)
  have hsum := card_sdiff_add_card_inter A B
  obtain ⟨heq,hcases⟩ := reduce_edits (a := ((A ∩ B).card : ℤ))
    (e := (S.card:ℤ) - (A ∩ B).card) (r := (B \ A).card)
    (n := S.card) (d := defects S) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hp
  have hw' := eq_of_subset_of_card_le hw (by omega)
  have hab : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  refine ⟨C,o,?_⟩
  rcases hcases with h|⟨h,h'⟩
  · have hb : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [Subset.antisymm hb hab] at hc
    have he' : S.image (label o) = A := congrArg (fun s : Finset Point => s.image (label o)) hw'.symm
    exact .inl ⟨hw',by rwa [he']⟩
  have he' : S.image (label o) = A := congrArg (fun s : Finset Point => s.image (label o)) hw'.symm
  exact .inr ⟨⟨hw',B,hc,by rwa [he'],by rw [he']; omega⟩,by omega⟩

-- Exact defect identity for deletion of one point. Here q counts a
-- missing completion on the erased singleton and t counts surviving
-- tangents whose partner was erased.
theorem one_hole_identity (hw : smoothSet S C.F = S) {B : Finset (Pt C)}
    (hc : letI := asGroup o (medial C); CompletionClosed (star o o) B)
    (hs : S.image (label o) ⊆ B) (hr : (B \ S.image (label o)).card = 1) :
    letI := asGroup o (medial C)
    let A := S.image (label o)
    let k := star o o
    let q := (missingPairs k (B \ A)).card
    let t := (A \ tangentPoints k A).card
    let f := (flexes k A).card
    q ≤ 1 ∧ t ≤ 4 ∧ f ≤ 3 ∧ 2*defects S + q + 3*t + 2*f = 3*S.card := by
  let _ := asGroup o (medial C)
  let A := S.image (label o)
  let k := star o o
  have hm : GroupModel S k (label o) := by
    have h := group_model o (medial C) S
    rw [hw] at h
    exact h
  have hh : CompletionClosed k B := hc
  change (B \ A).card = 1 at hr
  refine ⟨?_,?_,flexes_le_three o (medial C) _,?_⟩
  · have h := card_le_card (show missingPairs k (B \ A) ⊆ (B \ A) ×ˢ (B \ A) from
      filter_subset _ _)
    rwa [card_product,hr,one_mul] at h
  · obtain ⟨z,hz⟩ := card_eq_one.mp hr
    apply le_trans _ (twice_le_four o (medial C) A (k-z))
    apply card_le_card
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hmiss : k - (x+x) ∉ A := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    have hmem : k - (x+x) ∈ B \ A :=
      mem_sdiff.mpr ⟨hh _ (hs hx) _ (hs hx),hmiss⟩
    rw [hz,mem_singleton] at hmem
    exact mem_filter.mpr ⟨hx,by rw [two_nsmul,← hmem,sub_sub_cancel]⟩
  · have h₁ := hh.complementary (B := A) hs
    rw [hr,mul_one] at h₁
    have h₂ := card_sdiff_add_card_eq_card
      (show tangentPoints k A ⊆ A from filter_subset _ _)
    have h₃ := card_missingPairs_identity k A
    have h₄ : 6 * triples S = (completionPairs k A).card := hm.count
    have ha : A.card = S.card := hm.card_labels
    rw [ha] at h₁ h₂ h₃
    have hpair := pair_equation S
    rw [Nat.mul_sub_one] at hpair
    have := Nat.le_mul_self S.card
    change 2*defects S + (missingPairs k (B \ A)).card +
      3*(A \ tangentPoints k A).card + 2*(flexes k A).card = 3*S.card
    omega

theorem OneHole.bounds (h : OneHole S C o) :
    3*S.card ≤ 2*defects S + 19 ∧ 2*defects S ≤ 3*S.card := by
  obtain ⟨hw,B,hc,hs,hr⟩ := h
  obtain ⟨hq,ht,hf,he⟩ := one_hole_identity (o := o) hw hc hs hr
  omega

theorem first_interval_iff (hn : 50000 ≤ S.card) :
    2*defects S ≤ 3*S.card ↔ ∃ C : Curve, ∃ o : Pt C, Complete S C o ∨ OneHole S C o := by
  constructor
  · intro hd
    obtain ⟨C,o,h⟩ := first_interval hn hd
    exact ⟨C,o,h.imp_right And.left⟩
  rintro ⟨C,o,h|h⟩
  · have := h.count
    omega
  exact h.bounds.2

theorem defect_gap (hn : 50000 ≤ S.card) :
    defects S ≤ S.card ∨ 3*S.card ≤ 2*defects S + 19 := by
  by_cases hd : 2*defects S ≤ 3*S.card
  · obtain ⟨C,o,h|⟨_,h⟩⟩ := first_interval hn hd
    · have := h.count
      exact .inl (by omega)
    exact .inr h
  exact .inr (by omega)

theorem second_band (hn : 50000 ≤ S.card) :
    S.card < defects S ∧ 2*defects S ≤ 3*S.card ↔
      ∃ C : Curve, ∃ o : Pt C, OneHole S C o := by
  constructor
  · rintro ⟨hd,hb⟩
    obtain ⟨C,o,h|⟨h,_⟩⟩ := first_interval hn hb
    · have := h.count
      omega
    exact ⟨C,o,h⟩
  rintro ⟨C,o,h⟩
  have := h.bounds
  omega

#print axioms one_hole_identity
#print axioms second_band
#print axioms first_interval
#print axioms first_interval_iff
#print axioms defect_gap
end Orchard.RealRows.Rigidity
