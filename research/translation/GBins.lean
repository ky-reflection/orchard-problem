import research.translation.GOrder
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

def bin (B : ℕ) (s : ℝ) := ⌊(B:ℝ)*(s+1)⌋₊

theorem bin_lt {B : ℕ} {s t : ℝ} (h : bin B s < bin B t) : s < t :=
  lt_of_not_ge fun e => h.not_ge (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (add_le_add_left e _) (Nat.cast_nonneg B)))

theorem bin_max (B : ℕ) {s : ℝ} (h : |s| ≤ 1) : bin B s ≤ 2*B := by
  apply Nat.floor_le_of_le
  push_cast
  nlinarith [(abs_le.mp h).2,Nat.cast_nonneg (α := ℝ) B]

theorem bin_close {B : ℕ} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (he : bin B s = bin B t) : (B:ℝ) * |t-s| ≤ 1 := by
  have ns : 0 ≤ (B:ℝ)*(s+1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.mp hs).1])
  have nt : 0 ≤ (B:ℝ)*(t+1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.mp ht).1])
  have a := Nat.floor_le ns
  have b := Nat.floor_le nt
  have c := Nat.lt_floor_add_one ((B:ℝ)*(s+1))
  have d := Nat.lt_floor_add_one ((B:ℝ)*(t+1))
  unfold bin at he
  rw [he] at a c
  rw [← abs_of_nonneg (Nat.cast_nonneg B : (0:ℝ) ≤ B),← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith

/-- Membership of a strip cannot alternate twice in the sorted order. -/
def Noncrossing (A T : Finset Point) (f : Point → ℝ) :=
  ∀ q ∈ A, ∀ r ∈ A, ∀ u ∈ A, ∀ v ∈ A, q ∈ T → r ∈ T → u ∉ T → v ∉ T →
    0 ≤ Rechart.sep (f q) (f r) (f u) (f v) ∧ f q ≠ f u

variable {A T : Finset Point} {f : Point → ℝ}

theorem strip_order {S : Finset Point} {g : Rechart} {p : Point} {d : Run}
    (h : d.Valid S p) (ht : d.Traced S p) (hp : g.good p)
    (hs : A ⊆ S.erase p) (ha : ∀ x ∈ A, g.Flat p x) :
    Noncrossing A d.partners (g.slope p) := by
  intro q hq r hr u hu v hv h1 h2 h3 h4
  refine ⟨(g.sign_iff hp (ha q hq) (ha r hr) (ha u hu) (ha v hv)).mp
    (Direction.interval h ht (hs hu) (hs hv) h3 h4 h1 h2),?_⟩
  intro e
  have t := (g.slope_eq hp (ha q hq) (ha u hu)).mp e.symm
  obtain ⟨z,hz,hc⟩ := h.pairs q h1
  rcases (hc.mem_iff (mem_erase.mp (hs hu)).2).mp t with e|e|e
  · exact (mem_erase.mp (hs hu)).1 e
  · exact h3 (e.symm ▸ h1)
  exact h3 (e.symm ▸ hz)

def mixed (A T : Finset Point) (f : Point → ℝ) (B i : ℕ) (s : Prop) :=
  ∃ q ∈ A, ∃ u ∈ A, q ∈ T ∧ u ∉ T ∧ bin B (f q) = i ∧ bin B (f u) = i ∧
    ((f q < f u ∧ s) ∨ (f u < f q ∧ ¬s))

theorem mixed_unique (h : Noncrossing A T f) (B : ℕ) (I : Finset ℕ) (s : Prop) :
    (I.filter fun i => mixed A T f B i s).card ≤ 1 := by
  have bad (i j : ℕ) (lt : i < j) (hi : mixed A T f B i s) (hj : mixed A T f B j s) : False := by
    obtain ⟨q,hq,u,hu,h1,h3,eq1,eq3,a⟩ := hi
    obtain ⟨r,hr,v,hv,h2,h4,eq2,eq4,b⟩ := hj
    have e := (h _ hq _ hr _ hu _ hv h1 h2 h3 h4).1
    unfold Rechart.sep at e
    have x := bin_lt (show bin B (f q) < bin B (f v) by omega)
    have y := bin_lt (show bin B (f u) < bin B (f r) by omega)
    rcases a with ⟨a,ha⟩|⟨a,ha⟩ <;> rcases b with ⟨b,hb⟩|⟨b,hb⟩
    · exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr a) (sub_pos.mpr x))
        (mul_neg_of_neg_of_pos (sub_neg.mpr y) (sub_pos.mpr b))).not_ge e
    · exact hb ha
    · exact ha hb
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr a) (sub_pos.mpr x))
      (mul_pos_of_neg_of_neg (sub_neg.mpr y) (sub_neg.mpr b))).not_ge e
  apply card_le_one_iff.mpr
  intro i j hi hj
  exact le_antisymm (le_of_not_gt fun e => bad j i e (mem_filter.mp hj).2 (mem_filter.mp hi).2)
    (le_of_not_gt fun e => bad i j e (mem_filter.mp hi).2 (mem_filter.mp hj).2)

def crowded (A : Finset Point) (f : Point → ℝ) (B : ℕ) :=
  A.filter fun x => 3 < (A.filter fun y => bin B (f y) = bin B (f x)).card

theorem count_fibres {X : Finset Point} (b : Point → ℕ) {I : Finset ℕ} {C : ℕ}
    (hs : ∀ x ∈ X, b x ∈ I) (h : ∀ i : ℕ, (X.filter fun x => b x = i).card ≤ C) :
    X.card ≤ I.card*C := by
  rw [card_eq_sum_card_fiberwise (f := b) (t := I) (fun x hx => hs x hx)]
  exact sum_le_card_nsmul _ _ _ fun i _ => h i

theorem thin (A : Finset Point) (f : Point → ℝ) (B : ℕ) (h : ∀ x ∈ A, |f x| ≤ 1) :
    A.card ≤ (crowded A f B).card + (2*B+1)*3 := by
  have hc : (A \ crowded A f B).card ≤ (range (2*B+1)).card * 3 := by
    apply count_fibres (fun x => bin B (f x))
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (bin_max _ (h _ (mem_sdiff.mp hx).1)))
    intro i
    by_cases e : (A.filter fun x => bin B (f x) = i).card ≤ 3
    · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans e
    have hem : ((A \ crowded A f B).filter fun x => bin B (f x) = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hs,rfl⟩ := mem_filter.mp hx
      have h := mem_sdiff.mp hs
      exact h.2 (mem_filter.mpr ⟨h.1,lt_of_not_ge e⟩)
    rw [hem,card_empty]
    omega
  rw [card_range] at hc
  have := card_sdiff_add_card_eq_card (show crowded A f B ⊆ A from filter_subset _ _)
  omega

/-- Apart from an exceptional subset E, each strip hits each bin at most
three times. Bins with more hits are charged to E or to the two transitions. -/
theorem crowded_strip (h : Noncrossing A T f) (B : ℕ) (E : Finset Point)
    (cap : ∀ i, (((A ∩ T) \ E).filter fun x => bin B (f x) = i).card ≤ 3) :
    (crowded A f B ∩ T).card ≤ 4*E.card + 6 := by
  let b := fun x => bin B (f x)
  let X := crowded A f B ∩ T
  let I := X.image b
  let J := fun s => I.filter fun i => mixed A T f B i s
  have bound : I ⊆ E.image b ∪ J True ∪ J False := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hq'⟩ := mem_inter.mp hq
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    by_cases he : b q ∈ E.image b
    · exact mem_union_left _ (mem_union_left _ he)
    have out : ∃ u ∈ A, b u = b q ∧ u ∉ T := by
      by_contra! hn
      apply hc.not_ge
      apply le_trans _ (cap (b q))
      apply card_le_card
      intro u hu
      obtain ⟨hu,e⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu,hn _ hu e⟩,
        fun k => he (mem_image.mpr ⟨_,k,e⟩)⟩,e⟩
    obtain ⟨u,hu,e,nu⟩ := out
    have hi : b q ∈ I := mem_image_of_mem _ hq
    rcases (h _ ha _ ha _ hu _ hu hq' hq' nu nu).2.lt_or_gt with l|l
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hi,q,ha,u,hu,hq',nu,rfl,e,.inl ⟨l,trivial⟩⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,q,ha,u,hu,hq',nu,rfl,e,.inr ⟨l,id⟩⟩)
  have hm : (X \ E).card ≤ I.card*3 := by
    apply count_fibres b (fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1)
    intro i
    apply le_trans _ (cap i)
    apply card_le_card
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    obtain ⟨hc,ht⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hc).1,ht⟩,he⟩,e⟩
  have ha : (J True).card ≤ 1 := mixed_unique h B I _
  have hb : (J False).card ≤ 1 := mixed_unique h B I _
  have := card_le_card bound
  have := card_union_le (E.image b ∪ J True) (J False)
  have := card_union_le (E.image b) (J True)
  have := card_image_le (s := E) (f := b)
  have := card_sdiff_add_card_inter X E
  have := card_le_card (inter_subset_right (s₁ := X) (s₂ := E))
  change X.card ≤ _
  omega

#print axioms strip_order
#print axioms crowded_strip

end FrameGrid
end Orchard.RealRows.TheoremC
