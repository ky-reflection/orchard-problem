import research.translation.VoteAbsorb
import research.translation.VoteMajority

/-!
A bounded real seed suffices for quadratically many internal ballots.
Only the exact incidence closure is used to select eligible votes.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Gluing
open Orchard.Dual (Spans)
open ProjectiveCubic (Curve asGroup group_model medial star label)
open Votes

variable {S U : Finset Point} {p x : Point} {D d : Run}

private theorem size (hv : d.Valid S p) : (d.region p).card = 2*d.m+3 := by
  rw [Run.region,card_union_of_disjoint hv.row_disjoint,hv.card,hv.rows_card]

theorem small_start (hv : d.Valid S p) {C : Curve} (hi : d.region p ⊆ smoothSet S C.F) :
    ∃ D : Run, Seed S p D ∧ (D.region p).card = 13 ∧ D.u = d.u ∧
      Grown S (D.region p) (d.region p) := by
  let D := {d with m := 5}
  have hm : D.m ≤ d.m := hv.five
  have v : D.Valid S p :=
    ⟨le_rfl,fun i h => hv.central i (h.trans_le hm),
      fun i j h k => hv.distinct i j (h.trans_le hm) (k.trans_le hm),
      fun i h => hv.plus i (h.trans_le hm),fun i h => hv.minus i (h.trans_le hm),
      fun i h => hv.outer i (h.trans_le hm)⟩
  have sub : D.region p ⊆ d.region p :=
    union_subset_union (union_subset_union (image_mono _ (range_mono hm))
      (image_mono _ (range_mono hm))) (Subset.refl _)
  have hcard : (D.region p).card = 13 := size v
  refine ⟨D,⟨v,C,sub.trans hi⟩,hcard,rfl,?_⟩
  have h : 10 ≤ (D.region p ∩ d.region p).card := by rw [inter_eq_left.mpr sub,hcard]; decide
  simpa only [union_eq_right.mpr sub] using (Grown.start.patch hv h)

theorem returns (hs : Spans S) (seed : Seed S p D)
    (hu : Grown S (D.region p) (d.region p)) {n : ℕ} (h : CrossScore S p x d n) :
    ReturnAt S (hull S (D.region p)) p x d n := by
  intro hn
  obtain ⟨b,e,i,j,hi,hj,hh,hc⟩ := h hn
  let f := if b then d.flip else d
  have he : f.region p = d.region p := by
    cases b
    · rfl
    change d.flip.region p = d.region p
    rw [Run.region,Run.partners_flip,Run.region]
    simp [Run.rows,Run.flip,insert_comm]
  have ha : 10 ≤ (d.region p ∩ e.region x).card := by
    rw [← he]
    rcases hh with h'|h'
    · apply hi.transverse_ten hs hj h'.1
      cases b <;> exact h'.2
    rw [inter_comm]
    exact hj.transverse_ten hs hi h'.1 h'.2
  refine ⟨⟨i,?_⟩,e,j,hj,subset_union_right.trans (within seed (hu.patch hj.valid ha)),hc⟩
  cases b
  · exact .inl hi
  exact .inr hi

theorem local_quadratic (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ (D.region p).card = 13 ∧
      let H := hull S (D.region p)
      S.card + 84 < 28 * H.card ∧
      S.card^2 < 224 * (accepted S H p D.u).card ∧
      ∃ T : Equiv.Perm Point, (∀ z ∈ S, T z ∈ S) ∧ T p = D.u ∧ T p ≠ p ∧
        ∀ z w, Parallel S H p D.u z w → T z = w := by
  let k := 2*(S.card/32)+3
  obtain ⟨M,h₁,h₂,h₃,h₄,h₅,h₆⟩ := parameters hn rfl (show k = _ from rfl)
  obtain ⟨hs,hl⟩ := initial hn hd
  obtain ⟨c,hc⟩ := not_sparse hs hl (k := k) (t := S.card/32) rfl h₁ h₂
    (force_gap hd (by unfold k at *; omega) h₃ h₄ h₅ hn)
  unfold Sparse at hc
  push Not at hc
  obtain ⟨p,hp,d,hc,F,hf,hfree,hm⟩ := hc
  have hv := c.valid p hp d hc
  let C : Curve := ⟨F,hf.1,hfree⟩
  have hi : d.region p ⊆ smoothSet S C.F := hv.row_smooth hf hfree
  obtain ⟨D,seed,hsize,he,hu⟩ := small_start hv (C := C) hi
  let H := hull S (D.region p)
  have sub : d.region p ⊆ H := within seed hu
  have hzero := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by simp [Run.rows])))).2
  let o := ProjectiveCubic.affinePoint C p hzero.1 hzero.2
  have hH : H ⊆ smoothSet S C.F := (terminal seed).sound o (hu.base.trans hi)
  let _ := asGroup o (medial C)
  have h : Labelled S H (star o o) (label o) p d :=
    ⟨hv,(group_model o (medial C) S).restrict hH,sub⟩
  obtain ⟨T,_,ht,hne,_,_,hmass⟩ := agreement_on c hs h (hH.trans (smoothSet_subset _ _))
    (fun x => returns hs seed hu (c.reciprocal_cross p d x))
  refine ⟨p,D,seed,hsize,?_,?_,?_⟩
  · have hh := sum_le_sum (s := d.partners) fun x _ =>
      ((price k).small (c.reciprocal p d x)).trans_eq (cap k)
    rw [sum_const,smul_eq_mul,hv.card] at hh
    have hkm : S.card < 56*d.m := by
      by_contra! hx
      nlinarith [Nat.mul_le_mul_left k hx]
    have := card_le_card sub
    rw [size hv] at this
    change S.card + 84 < 28 * H.card
    omega
  · have hb := (hmass k).trans (accepted_mass (subset_union_left.trans sub))
    rw [ht,← he] at hb
    have hk : S.card < 16*k := by unfold k; omega
    change S.card^2 < 224 * (accepted S H p D.u).card
    nlinarith [Nat.mul_le_mul_right S.card hk.le]
  · obtain ⟨T',hT',he',h'⟩ := global_shift seed (terminal seed) h.pivot h.up
    rw [he]
    exact ⟨T',hT',he',he'.trans ht.symm ▸ hne,h'⟩

#print axioms local_quadratic
-- A ballot certifies two arrows of the SAME class. Thus the electorate
-- lives in the image times the domain, with no loss from sparse targets.
def domain (S H : Finset Point) (a b : Point) :=
  H.filter fun z => ∃ w, Parallel S H a b z w

theorem active_step (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ (D.region p).card = 13 ∧
      let H := hull S (D.region p)
      let B := domain S H p D.u
      S.card^2 < 224 * (accepted S H p D.u).card ∧ S.card < 15 * B.card ∧
      ∃ T : Equiv.Perm Point, (∀ z ∈ S, T z ∈ S) ∧ T p = D.u ∧ T p ≠ p ∧
        ∀ z ∈ B, Parallel S H p D.u z (T z) ∧ (contrary S H p D.u z (T z)).card ≤ 2 := by
  obtain ⟨p,D,hs,hsize,_,hb,T,hT,ht,hne,he⟩ := local_quadratic hn hd
  let H := hull S (D.region p)
  let B := domain S H p D.u
  have hsub : accepted S H p D.u ⊆ (B.image T) ×ˢ B := by
    rintro ⟨x,z⟩ hx
    obtain ⟨w,hv⟩ := (mem_filter.mp hx).2
    have hz := ballot hv
    obtain ⟨ha,hu,hx',_,_,y,hy,t,ht',r,_,h₁,h₂,_,_⟩ := hv
    have hyx : Parallel S H p D.u y x :=
      .bridge ha hu hy hx' ht' h₁ h₂.swap_last
    exact mem_product.mpr ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,x,hyx⟩,he _ _ hyx⟩,
      mem_filter.mpr ⟨hz.ends.2.2.1,w,hz⟩⟩
  refine ⟨p,D,hs,hsize,hb,?_,T,hT,ht,hne,?_⟩
  · have h := card_le_card hsub
    rw [card_product,card_image_of_injective _ T.injective] at h
    change S.card < 15 * B.card
    change S.card^2 < 224 * (accepted S H p D.u).card at hb
    by_contra! hle
    nlinarith [Nat.mul_le_mul hle hle]
  intro z hz
  obtain ⟨w,hw⟩ := (mem_filter.mp hz).2
  rw [he _ _ hw]
  exact ⟨hw,dissent hs (terminal hs) (terminal hs) hw⟩

#print axioms active_step

end Orchard.RealRows.Gluing
