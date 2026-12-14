import Orchard.DualMissing

/-!
# Two missing neighbours and the charge at a regular endpoint

If one lateral triangle cannot use a regular endpoint, it can
supply twelve on its own. If both endpoints are regular the
two prices are at least six each.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

def rimRate (S A : Finset Point) : ℕ :=
  if A ∈ guarded S then 17 else
  if (forward S A 0).Nonempty then
    if A ∈ hotRegular S ∨ A ∈ wideBank S then 6 else 0
  else if (touch S A).card ≤ 1 then
    if A ∈ multiple S ∨ ¬ NoHigh S A then 12 else 8
  else 4

variable {S A : Finset Point} {p q x : Point}

theorem owns_side (hs : Spans S) (hn : maxLine S + 4 < S.card) (f : Face S A x p q)
    (ho : pointsOn S (line p q) = {p,q}) (hnp : ¬ Tri S (flip A p))
    (hi : flip A q ∈ interiorCorners S p q)
    (he : ¬ (forward S A 0).Nonempty) : (touch S A).card ≤ 1 := by
  have ht := (mem_filter.mp (mem_filter.mp hi).1).2.1
  refine one_bank hs hn f ho hnp ht ?_
  rintro (h|⟨y,g,hy,ht'⟩)
  · exact he h
  have := f.tri.unique f.second f.third f.qr f.first f.pq f.pr g.first g.pq g.pr
  subst y
  exact f.no_second hs hn ho hi hy ht'

theorem lateral_broken (f : Face S A x p q) (ho : pointsOn S (line p q) = {p,q})
    (hi : flip A q ∈ interiorCorners S p q) : A ∈ broken S 0 := by
  have hc : A ∈ beside S p q :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨f.tri.1,f.tri,f.second,f.third⟩,
      .inr (mem_filter.mp hi).1⟩
  exact beside_broken f.qr (by simp [ho,f.qr]) hc

theorem single_rim (hs : Spans S) (hn : maxLine S + 4 < S.card) (f : Face S A x p q)
    (ho : pointsOn S (line p q) = {p,q}) (hnp : ¬ Tri S (flip A p))
    (hi : flip A q ∈ interiorCorners S p q) (he : (pointsOn S (line p x)).card ≠ 3) :
    12 ≤ rimRate S A := by
  have hf : ¬ (forward S A 0).Nonempty := by
    intro h
    apply he
    rw [line_unique (show IsLine (line p x) from ⟨p,x,f.pq.symm,rfl⟩)
      (right_mem_line p x) (left_mem_line p x) f.pq]
    exact f.tri.adjacent_regular f.first f.second f.pq (corner_exit f ho h)
  have hh := owns_side hs hn f ho hnp hi hf
  have hd : A ∈ multiple S ∨ ¬ NoHigh S A := by
    by_cases hh : NoHigh S A
    · left
      have := hh p f.second x f.first f.pq.symm
      have ho' := corner_pair (sides_subset _ _ f.second) (sides_subset _ _ f.first)
        f.pq.symm (by omega)
      have hv : {p,x} ⊆ missingSides S A :=
        insert_subset (mem_filter.mpr ⟨f.second,hnp⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨f.first,f.no_second hs hn ho hi ho'⟩))
      exact mem_filter.mpr ⟨lateral_broken f ho hi,by simpa [f.pq.symm] using card_le_card hv⟩
    exact .inr hh
  rw [rimRate,ite_eq_right hf,ite_eq_left hh,ite_eq_left hd]
  split <;> decide

theorem paired_rim (hs : Spans S) (hn : maxLine S + 4 < S.card) (f : Face S A x p q)
    (ho : pointsOn S (line p q) = {p,q})
    (hnp : ¬ Tri S (flip A p)) (hi : flip A q ∈ interiorCorners S p q)
    (he : ∃ y, Face S (oppositeSector A p q) y q p ∧ (pointsOn S (line q y)).card = 3) :
    6 ≤ rimRate S A := by
  unfold rimRate
  by_cases h : A ∈ guarded S
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  by_cases hf : (forward S A 0).Nonempty
  · have hg := corner_exit f ho hf
    have hb := lateral_broken f ho hi
    have hd : A ∈ sideDemand S :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,h⟩,exit_no_high f ho hg⟩,hf⟩
    have hw : A ∈ hotRegular S ∨ A ∈ wideBank S := by
      by_cases hl : (sides S (flip A p)).card ≤ 4
      · exact .inl (mem_filter.mpr ⟨hd,x,p,q,f,hg,hnp,hl,ho,hi,he⟩)
      exact .inr (mem_filter.mpr ⟨hb,p,f.second,by omega⟩)
    rw [ite_eq_left hf,ite_eq_left hw]
  rw [ite_eq_right hf,ite_eq_left (owns_side hs hn f ho hnp hi hf)]
  split <;> decide

theorem rim_pair_sum (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ interiorCorners S p q)
    (hd : ¬ Tri S (oppositeSector A p q)) :
    12 ≤ rimRate S (flip A p) + rimRate S (flip A q) := by
  obtain ⟨_,hb,hc⟩ := interior_wing hs hn hpq ho ha
  obtain ⟨_,tB,bp,bq⟩ := mem_filter.mp hb
  obtain ⟨_,tC,cp,cq⟩ := mem_filter.mp hc
  obtain ⟨x,hx,hxp,hxq,_⟩ := tB.third bp bq hpq
  obtain ⟨y,hy,hyp,hyq,_⟩ := tC.third cp cq hpq
  have f : Face S (flip A p) x q p := ⟨tB,hx,bq,bp,hxq,hxp,hpq.symm⟩
  have g : Face S (flip A q) y p q := ⟨tC,hy,cp,cq,hyp,hyq,hpq⟩
  have hd' : ¬ Tri S (flip (flip A q) p) := by rwa [flip_comm A q p]
  have hi : flip (flip A p) p ∈ interiorCorners S q p :=
    by rw [flip_flip]; exact interior_swap ha
  have hi' : flip (flip A q) q ∈ interiorCorners S p q := by rwa [flip_flip]
  by_cases he : (pointsOn S (line q x)).card = 3
  · by_cases he' : (pointsOn S (line p y)).card = 3
    · have h₁ := paired_rim hs hn f (pair_reverse hpq ho) hd hi
        (by rw [oppositeSector,flip_comm _ q p,flip_flip]; exact ⟨y,g,he'⟩)
      have h₂ := paired_rim hs hn g ho hd' hi'
        (by rw [oppositeSector,flip_comm _ p q,flip_flip]; exact ⟨x,f,he⟩)
      omega
    have := single_rim hs hn g ho hd' hi' he'
    omega
  have := single_rim hs hn f (pair_reverse hpq ho) hd hi he
  omega

end Orchard.Dual

#print axioms Orchard.Dual.single_rim
#print axioms Orchard.Dual.rim_pair_sum
