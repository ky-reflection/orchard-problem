import research.phase86.GPRunOrder

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

variable {S X T : Finset Point} {R : Point → ℕ} {z : Point} {m L : ℕ} {d : Run}

theorem Slots.solid_loss (slots : Slots X R) (h : d.Valid S z)
    (sub : T ⊆ finiteAt S z ∩ d.partners) (sol : Solid (finiteAt S z) T (radial z))
    (hs : X ⊆ S) (hx : d.partners ⊆ X) (hm : 1 ≤ m) (L : ℕ) :
    (T \ starts S X R m L).card * L ≤ 6*m*(66*L+64*d.m) := by
  by_cases hn : T.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image T (radial z) hn
    obtain ⟨b,hb,hmax⟩ := exists_max_image T (radial z) hn
    let D := T.image (radial z)
    have clean : Clean S z D := solid_clean h sub sol
    have hD : D.card ≤ 2*d.m := card_image_le.trans
      ((card_le_card (sub.trans inter_subset_right)).trans_eq h.card)
    let left := radial z a
    let right := radial z b
    let Z := fun side => missed R X side z left right D m L
    have hd (side : Bool) (p : Point) (hp : p ∈ X) (h' : inSlice side z left right p) :
        radial z p ∈ D := by
      have ne : p.1 ≠ z.1 := by
        rcases h' with ⟨h',_⟩
        cases side
        · exact (show p.1 < z.1 from h').ne
        · exact (show z.1 < p.1 from h').ne'
      exact clean.full _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
        p (hs hp) ne h'.2.1 h'.2.2
    have cov : T \ starts S X R m L ⊆ Z false ∪ Z true := by
      intro p hp
      obtain ⟨hp,hne⟩ := mem_sdiff.mp hp
      obtain ⟨hp',hp''⟩ := mem_inter.mp (sub hp)
      have hz := (mem_filter.mp hp').2
      have pay (side : Bool) (he : sameSide side z p) : p ∈ Z side := by
        refine mem_filter.mpr ⟨hx hp'',⟨he,hmin p hp,hmax p hp⟩,?_⟩
        rintro ⟨U,hU⟩
        exact hne (mem_filter.mpr ⟨hx hp'',z,D,U,hU,clean⟩)
      exact mem_union.mpr (hz.lt_or_gt.imp (fun e => pay false e) (fun e => pay true e))
    have ha' : (Z false).card*L ≤ _ := slots.loss false z left right D m L hm (hd false)
    have hb' : (Z true).card*L ≤ _ := slots.loss true z left right D m L hm (hd true)
    apply (Nat.mul_le_mul_right L ((card_le_card cov).trans (card_union_le _ _))).trans
    linarith only [ha',hb',Nat.mul_le_mul_left m hD]
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

theorem Slots.vertical (slots : Slots X R) (x : ℝ) :
    (X.filter fun p => p.1 = x).card ≤ 3 := by
  apply le_trans _ (card_range 3).le
  apply card_le_card_of_injOn R
  · exact fun p hp => mem_range.mpr (slots.few _ (mem_filter.mp hp).1)
  intro p hp q hq eq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  exact (slots.sectionAt (R q)).inj (mem_filter.mpr ⟨hp,eq⟩) (mem_filter.mpr ⟨hq,rfl⟩)
    (hp'.trans hq'.symm)

/-- Raw loss on the complete set of run partners, including the vertical
    direction. There is no general-position assumption on the ambient set. -/
theorem Slots.run_loss (slots : Slots X R) (h : d.Valid S z) (ht : d.Traced S z)
    (hs : X ⊆ S) (hx : d.partners ⊆ X) (hm : 1 ≤ m) (L : ℕ) :
    (d.partners \ starts S X R m L).card * L ≤ 3*L + 12*m*(66*L+64*d.m) := by
  obtain ⟨U,V,eq,hU,hV⟩ := split_run h ht
  have su : U ⊆ finiteAt S z ∩ d.partners := by rw [eq]; exact subset_union_left
  have sv : V ⊆ finiteAt S z ∩ d.partners := by rw [eq]; exact subset_union_right
  let B := starts S X R m L
  have cov : d.partners \ B ⊆ (X.filter fun x => x.1 = z.1) ∪ ((U \ B) ∪ (V \ B)) := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
    by_cases hv : p.1 = z.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx hp,hv⟩)
    have hmem : p ∈ finiteAt S z ∩ d.partners := mem_inter.mpr
      ⟨mem_filter.mpr ⟨hs (hx hp),hv⟩,hp⟩
    rw [eq] at hmem
    exact mem_union_right _ (mem_union.mpr ((mem_union.mp hmem).imp
      (fun u => mem_sdiff.mpr ⟨u,hb⟩) (fun v => mem_sdiff.mpr ⟨v,hb⟩)))
  have hsize : (d.partners \ B).card ≤ 3+((U \ B).card + (V \ B).card) :=
    (card_le_card cov).trans ((card_union_le _ _).trans
      (Nat.add_le_add (slots.vertical _) (card_union_le _ _)))
  apply (Nat.mul_le_mul_right L hsize).trans
  have hu := slots.solid_loss h su hU hs hx hm L
  have hv := slots.solid_loss h sv hV hs hx hm L
  unfold B
  linarith only [hu,hv]

def goodCols (S X : Finset Point) (R : Point → ℕ) (m L : ℕ) (d : Run) :=
  (range d.m).filter fun i => d.q i ∈ starts S X R m L ∧ d.r i ∈ starts S X R m L

theorem Slots.good_partners (slots : Slots X R) (h : d.Valid S z) (ht : d.Traced S z)
    (hs : X ⊆ S) (hx : d.partners ⊆ X) (hm : 1 ≤ m)
    (hl : 10000*m ≤ L) (hd : 10000*m ≤ d.m) :
    4*(d.partners \ starts S X R m L).card ≤ d.m := by
  have raw := slots.run_loss h ht hs hx hm L
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  have h₁ := Nat.mul_le_mul_right L hd
  have h₂ := Nat.mul_le_mul_right d.m hl
  have h₃ := Nat.mul_le_mul_right L hm
  linarith only [raw,h₁,h₂,h₃,Nat.zero_le (d.m*L)]

theorem Slots.good_pairs (slots : Slots X R) (h : d.Valid S z) (ht : d.Traced S z)
    (hs : X ⊆ S) (hx : d.partners ⊆ X) (hm : 1 ≤ m)
    (hl : 10000*m ≤ L) (hd : 10000*m ≤ d.m) :
    d.m ≤ 2*(goodCols S X R m L d).card := by
  let B := starts S X R m L
  let Y := d.partners \ B
  let U := (range d.m).filter fun i => d.q i ∉ B
  let V := (range d.m).filter fun i => d.r i ∉ B
  have hu : U.card ≤ Y.card := by
    apply card_le_card_of_injOn d.q
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨Run.q_mem (mem_range.mp hi),hb⟩
    · intro i hi j hj he
      exact of_not_not (fun ne => h.q_ne (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) ne he)
  have hv : V.card ≤ Y.card := by
    apply card_le_card_of_injOn d.r
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨Run.r_mem (mem_range.mp hi),hb⟩
    · intro i hi j hj he
      exact of_not_not (fun ne => h.r_ne (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) ne he)
  let W := goodCols S X R m L d
  have cov : range d.m ⊆ W ∪ (U ∪ V) := by
    intro i hi
    by_cases hq : d.q i ∈ B
    · by_cases hr : d.r i ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hq,hr⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,hr⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hq⟩))
  have bound : d.m ≤ W.card + (Y.card + Y.card) := by
    apply (card_range d.m).symm.le.trans
    exact (card_le_card cov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hu hv)) _))
  have h' : 4*Y.card ≤ d.m := slots.good_partners h ht hs hx hm hl hd
  change d.m ≤ 2*W.card
  omega

#print axioms Slots.solid_loss
#print axioms Slots.vertical
#print axioms Slots.run_loss
#print axioms Slots.good_partners
#print axioms Slots.good_pairs
end
end OrchardAudit86.GP.Arc
