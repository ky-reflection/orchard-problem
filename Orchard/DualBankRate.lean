import Orchard.DualBank
import Orchard.DualWide

/-!
# Pricing the lateral triangles of a three-triangle square

A flanked triangle receives seventeen. A side with an exit
receives at least two and receives four in the contested case.
If its opposite side needs no payment, that side is counted at
only one ordinary corner and can supply the whole eight.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

def bankRate (S A : Finset Point) : ℕ :=
  if A ∈ guarded S then 17 else
  if (forward S A 0).Nonempty then
    if A ∈ hotSide S ∨ A ∈ wideBank S then 4 else 2
  else if (touch S A).card ≤ 1 then 8 else 4

def sectorRate (S : Finset Point) (p q : Point) (A : Finset Point) : ℕ :=
  if A ∈ beside S p q then bankRate S A else 0

variable {S A : Finset Point} {p q x : Point}

theorem rate_floor (S A : Finset Point) : 2 ≤ bankRate S A := by
  unfold bankRate
  split_ifs <;> decide

theorem guarded_rate (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ flanked S p q) : sectorRate S p q A = 17 := by
  have hc : (pointsOn S (line p q)).card = 2 := by simp [ho,hpq]
  have hg : A ∈ guarded S := mem_biUnion.mpr ⟨line p q,
    mem_ordinaryLines.mpr ⟨⟨p,q,hpq,rfl⟩,hc⟩,
    mem_filter.mpr ⟨flanked_broken hpq hc ha,p,q,hpq,rfl,ha⟩⟩
  have ht : A ∈ beside S p q :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,.inl (mem_filter.mp ha).2.1⟩
  rw [sectorRate,ite_eq_left ht,bankRate,ite_eq_left hg]

theorem single_rate (hs : Spans S) (hn : maxLine S + 4 < S.card) (f : Face S A x p q)
    (ho : pointsOn S (line p q) = {p,q}) (hnp : ¬ Tri S (flip A p)) (htq : Tri S (flip A q))
    (he : ¬ PayingSide S A p q) : 8 ≤ bankRate S A := by
  have hh := one_bank hs hn f ho hnp htq he
  have hf : ¬ (forward S A 0).Nonempty := fun h => he (.inl h)
  unfold bankRate
  split_ifs <;> decide

theorem paired_rate (f : Face S A x p q) (ho : pointsOn S (line p q) = {p,q})
    (hnp : ¬ Tri S (flip A p)) (hi : flip A q ∈ interiorCorners S p q)
    (he : PayingSide S (oppositeSector A p q) q p) : 4 ≤ bankRate S A := by
  unfold bankRate
  by_cases h : A ∈ guarded S
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  by_cases hf : (forward S A 0).Nonempty
  · have hg := corner_exit f ho hf
    have hb : A ∈ broken S 0 := by
      have hc : A ∈ beside S p q :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨f.tri.1,f.tri,f.second,f.third⟩,
          .inr (mem_filter.mp hi).1⟩
      exact beside_broken f.qr (by simp [ho,f.qr]) hc
    have hd : A ∈ sideDemand S :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,h⟩,exit_no_high f ho hg⟩,hf⟩
    have hw : A ∈ hotSide S ∨ A ∈ wideBank S := by
      by_cases hl : (sides S (flip A p)).card ≤ 4
      · exact .inl (mem_filter.mpr ⟨hd,x,p,q,f,hg,hnp,hl,ho,hi,he⟩)
      exact .inr (mem_filter.mpr ⟨hb,p,f.second,by omega⟩)
    rw [ite_eq_left hf,ite_eq_left hw]
  rw [ite_eq_right hf]
  split <;> decide

theorem paired_sum (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ interiorCorners S p q)
    (hd : ¬ Tri S (oppositeSector A p q)) :
    8 ≤ sectorRate S p q (flip A p) + sectorRate S p q (flip A q) := by
  obtain ⟨_,hb,hc⟩ := interior_wing hs hn hpq ho ha
  have ht := (mem_filter.mp ha).1
  have hbt : flip A p ∈ beside S p q :=
    mem_filter.mpr ⟨hb,.inl (by rwa [flip_flip])⟩
  have hct : flip A q ∈ beside S p q :=
    mem_filter.mpr ⟨hc,.inr (by rwa [flip_flip])⟩
  rw [sectorRate,ite_eq_left hbt,sectorRate,ite_eq_left hct]
  obtain ⟨_,tB,bp,bq⟩ := mem_filter.mp hb
  obtain ⟨_,tC,cp,cq⟩ := mem_filter.mp hc
  obtain ⟨x,hx,hxp,hxq,_⟩ := tB.third bp bq hpq
  obtain ⟨y,hy,hyp,hyq,_⟩ := tC.third cp cq hpq
  have f : Face S (flip A p) x q p := ⟨tB,hx,bq,bp,hxq,hxp,hpq.symm⟩
  have g : Face S (flip A q) y p q := ⟨tC,hy,cp,cq,hyp,hyq,hpq⟩
  have hd' : ¬ Tri S (flip (flip A q) p) := by rwa [flip_comm A q p]
  have t := (mem_filter.mp ht).2.1
  by_cases he : PayingSide S (flip A p) q p
  · by_cases he' : PayingSide S (flip A q) p q
    · have h₁ := paired_rate f (pair_reverse hpq ho) hd
        (by rw [flip_flip]; exact interior_swap ha)
        (by rwa [oppositeSector,flip_comm _ q p,flip_flip])
      have h₂ := paired_rate g ho hd' (by rwa [flip_flip])
        (by rwa [oppositeSector,flip_comm _ p q,flip_flip])
      omega
    have := single_rate hs hn g ho hd' (by rwa [flip_flip]) he'
    omega
  have := single_rate hs hn f (pair_reverse hpq ho) hd (by rwa [flip_flip]) he
  omega

end Orchard.Dual

#print axioms Orchard.Dual.guarded_rate
#print axioms Orchard.Dual.paired_sum
