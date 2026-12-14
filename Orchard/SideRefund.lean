import Orchard.FrozenBanks

/-!
# Side demands paid either by a frozen direction or a discarded mark

For a broken triangle with an exit and an ordinary corner next to
a nontriangle, use one regular end of the shared side. If the next
central sector is good it determines a discarded mark, from which
the original triangle is recovered. Otherwise the direction of the
exit at this vertex is frozen.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p q x r : Point}

def refund (S : Finset Point) (f : Mark) : Finset Point :=
  if h : ∃ p, Regular S f.2.1 f.2.2 p then flip (flip f.1 f.2.2) (Classical.choose h)
  else ∅

def refunded (S : Finset Point) := (discarded S).image (refund S)

theorem refund_of_turn (hs : Spans S) (hf : Face S A x p q) (hr : Regular S x p r)
    (ha : ¬ Good S A) (hb : ¬ Tri S (flip A p)) (hg : Good S (flip (flip A p) r)) :
    A ∈ refunded S := by
  let B := flip A p
  let J := flip B r
  have hm : r ∈ sides S B := hf.tri.rotate hf.second hf.first hr.swap
  have hx : x ∈ sides S J := (hf.tri.across_pair hf.first hf.second hr).2
  have ht : B ∈ nontriangles S := by
    have hc : B ∈ chambers S := flip_chamber hf.second
    refine mem_filter.mpr ⟨hc,?_⟩
    have := hs.sides hc
    change ¬ Tri S B at hb
    exact by_contra fun h => hb ⟨hc,by omega⟩
  have hh : (J,x,r) ∈ enteringGood S (nontriangles S) := by
    have he : flip J r = B := flip_flip B r
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_flags.mpr ⟨hg.1,hx,flip_side hm,hr.pr⟩,
      by rw [he]; exact ht⟩,hg⟩
  have he : (J,x,r) ∉ eligible S := by
    intro h
    obtain ⟨_,a,hu,hg⟩ := mem_filter.mp h
    have hap : a = p := hu.unique hr.swap_last
    subst a
    change Good S (flip (flip (flip (flip A p) r) r) p) at hg
    rw [flip_flip,flip_flip] at hg
    exact ha hg
  refine mem_image.mpr ⟨(J,x,r),mem_sdiff.mpr ⟨hh,he⟩,?_⟩
  have hn : ∃ a, Regular S x r a := ⟨p,hr.swap_last⟩
  have heq := (Classical.choose_spec hn).unique hr.swap_last
  simp only [refund,dite_eq_left hn,heq,J,B,flip_flip]

theorem side_shape (ha : A ∈ sideDemand S) :
    ∃ x p q, Face S A x p q ∧ ¬ Good S A ∧ Good S (flip A x) ∧ ¬ Tri S (flip A p) := by
  obtain ⟨ha,x,hx⟩ := mem_filter.mp ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  obtain ⟨hm,ht⟩ := mem_filter.mp ha
  have hbad : ¬ Good S A := (mem_filter.mp hm).2
  have hg := good_of_forward hx
  have hxs := (mem_filter.mp hx).1
  have hnot := hbad
  unfold Good at hnot
  push Not at hnot
  obtain ⟨p,hp,q,hq,hpq,hne⟩ := hnot ht
  have hl : line p q ∈ lines S := mem_image.mpr ⟨(p,q),mem_offDiag.mpr
    ⟨sides_subset _ _ hp,sides_subset _ _ hq,hpq⟩,rfl⟩
  have ho : (pointsOn S (line p q)).card = 2 := by
    have := (mem_lines.mp hl).2
    have := hs _ hp _ hq hpq
    omega
  have hxp : x ≠ p := by
    rintro rfl
    exact hne (ht.adjacent_regular hp hq hpq hg)
  have hxq : x ≠ q := by
    rintro rfl
    apply hne
    rw [line_unique (l := line p x) ⟨p,x,hpq,rfl⟩ (right_mem_line _ _) (left_mem_line _ _) hpq.symm]
    exact ht.adjacent_regular hq hp hpq.symm hg
  by_cases h₁ : Tri S (flip A p)
  · by_cases h₂ : Tri S (flip A q)
    · exfalso
      have he := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq ho.le
      have hf : A ∈ flanked S p q := mem_filter.mpr ⟨mem_filter.mpr ⟨ht.1,ht,hp,hq⟩,
        mem_filter.mpr ⟨h₁.1,h₁,flip_side hp,ht.ordinary_side hp hq hpq he⟩,
        mem_filter.mpr ⟨h₂.1,h₂,ht.ordinary_side hq hp hpq.symm (pair_reverse hpq he),flip_side hq⟩⟩
      exact hn (mem_biUnion.mpr ⟨line p q,mem_filter.mpr ⟨hl,ho⟩,
        mem_filter.mpr ⟨ha,p,q,hpq,rfl,hf⟩⟩)
    · exact ⟨x,q,p,⟨ht,hxs,hq,hp,hxq,hxp,hpq.symm⟩,hbad,hg,h₂⟩
  · exact ⟨x,p,q,⟨ht,hxs,hp,hq,hxp,hxq,hpq⟩,hbad,hg,h₁⟩

theorem side_payment (hs : Spans S) (ha : A ∈ sideDemand S) (hn : A ∉ refunded S) :
    ∃ x ∈ S, ∃ l ∈ frozenLines S x, A ∈ sideFees S x l := by
  obtain ⟨x,p,q,hf,hbad,hg,hb⟩ := side_shape ha
  have hx := sides_subset _ _ hf.first
  obtain ⟨r,hr⟩ := Regular.third hx (sides_subset _ _ hf.second) hf.pq
    (hf.tri.adjacent_regular hf.first hf.second hf.pq hg)
  have hbad' : ¬ Good S (flip (flip A p) r) := fun h => hn (refund_of_turn hs hf hr hbad hb h)
  have hfr := side_frozen hs hf hr hbad hbad'
  refine ⟨x,hx,line x p,mem_filter.mpr
    ⟨mem_tripleLines.mpr ⟨⟨x,p,hf.pq,rfl⟩,hr.card⟩,left_mem_line _ _,hfr⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hf.tri.1,hf.tri,hf.first,p,hf.second,hf.pq,rfl⟩,hbad,hg,?_⟩⟩
  intro t ht htx hl
  rw [hf.tri.same hs hf.first hf.second hf.pq ht htx.symm hl]
  exact hb

end Orchard.Dual

#print axioms Orchard.Dual.refund_of_turn
#print axioms Orchard.Dual.side_shape
#print axioms Orchard.Dual.side_payment
