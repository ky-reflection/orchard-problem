import research.phase86.GPWindow
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section
variable {T : Finset Point} {k : ℕ} {f : Point → ℝ}

def TwiceAtMost (T : Finset Point) (f : Point → ℝ) : Prop :=
  ∀ t : ℝ, (T.filter fun p => f p = t).card ≤ 2

theorem TwiceAtMost.restrict {U : Finset Point} (h : TwiceAtMost T f) (e : U ⊆ T) :
    TwiceAtMost U f := fun t => (card_le_card (filter_subset_filter _ e)).trans (h t)

theorem median (h : TwiceAtMost T f) (size : 2*k+3 ≤ T.card) :
    ∃ t : ℝ, k ≤ (T.filter fun p => f p < t).card ∧ k ≤ (T.filter fun p => t < f p).card := by
  let D t := T.filter fun p => f p < t
  let E t := T.filter fun p => t < f p
  have split (t) : (D t).card + (E t).card + (T.filter fun p => f p = t).card = T.card := by
    unfold D E
    rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    conv_rhs => rw [show T.card = ∑ _ ∈ T, (1:ℕ) by simp]
    refine sum_congr rfl ?_
    intro p _
    split_ifs <;> first | rfl | grind
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,ma⟩ := exists_max_image T f ne
  let U := T.filter fun p => k ≤ (D (f p)).card
  have au : a ∈ U := by
    have eq : E (f a) = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (ma p (mem_filter.mp hp).1).not_gt (mem_filter.mp hp).2
    have c := split (f a)
    rw [eq,card_empty] at c
    have := h (f a)
    exact mem_filter.mpr ⟨ha,by omega⟩
  obtain ⟨p,hp,mp⟩ := exists_min_image U f ⟨a,au⟩
  refine ⟨f p,(mem_filter.mp hp).2,?_⟩
  have b : (D (f p)).card ≤ k + 1 := by
    by_cases d : (D (f p)).Nonempty
    · obtain ⟨q,hq,mq⟩ := exists_max_image _ f d
      have e : (D (f q)).card < k := by
        by_contra! a
        exact (mp q (mem_filter.mpr ⟨(mem_filter.mp hq).1,a⟩)).not_gt (mem_filter.mp hq).2
      have sub : D (f p) ⊆ D (f q) ∪ (T.filter fun z => f z = f q) := by
        intro r hr
        have mr := (mem_filter.mp hr).1
        rcases (mq r hr).eq_or_lt with a|a
        · exact mem_union_right _ (mem_filter.mpr ⟨mr,a⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mr,a⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      have z := h (f q)
      omega
    rw [not_nonempty_iff_eq_empty.mp d,card_empty]
    omega
  have e := split (f p)
  have t := h (f p)
  change k ≤ (E (f p)).card
  omega

def abscissa (p : Point) := p.1
def Apart (f : Point → ℝ) (up : Bool) (U V : Finset Point) : Prop :=
  ∀ p ∈ U, ∀ q ∈ V, p.1 < q.1 ∧ (if up then f p < f q else f q < f p)

theorem split_box (hx : TwiceAtMost T abscissa) (hy : TwiceAtMost T f)
    (size : 4*k+9 ≤ T.card) :
    ∃ (U V : Finset Point) (up : Bool), U ⊆ T ∧ V ⊆ T ∧ k ≤ U.card ∧ k ≤ V.card ∧
      Apart f up U V := by
  obtain ⟨x,h₁,h₂⟩ := median (k := 2*k+3) hx (by omega)
  let L := T.filter fun p => abscissa p < x
  let R := T.filter fun p => x < abscissa p
  have l : L ⊆ T := filter_subset _ _
  have r : R ⊆ T := filter_subset _ _
  obtain ⟨y,a,b⟩ := median (k := k) (hy.restrict l) (by change 2*k+3 ≤ L.card at h₁; omega)
  obtain ⟨z,c,d⟩ := median (k := k) (hy.restrict r) (by change 2*k+3 ≤ R.card at h₂; omega)
  have e (p) (hp : p ∈ L) (q) (hq : q ∈ R) : p.1 < q.1 :=
    lt_trans (mem_filter.mp hp).2 (mem_filter.mp hq).2
  rcases le_total y z with h|h
  · refine ⟨_,_,true, (filter_subset _ _).trans l,(filter_subset _ _).trans r,a,d,?_⟩
    intro p hp q hq
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    obtain ⟨hq,v⟩ := mem_filter.mp hq
    exact ⟨e _ hp _ hq,(u.trans_le h).trans v⟩
  · refine ⟨_,_,false,(filter_subset _ _).trans l,(filter_subset _ _).trans r,b,c,?_⟩
    intro p hp q hq
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    obtain ⟨hq,v⟩ := mem_filter.mp hq
    exact ⟨e _ hp _ hq,(v.trans_le h).trans u⟩

#print axioms median
#print axioms split_box
end
end OrchardAudit86.GP.Arc
