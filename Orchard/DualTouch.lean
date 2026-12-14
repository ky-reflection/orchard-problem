import Orchard.DualBesidePrice

/-!
# How often a broken triangle occurs in the crossing sum

A neighbouring triangle rules out the ordinary corner at the
other end of that side. An exit rules out both incident corners.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {l : Set Point} {p q r : Point}

theorem Face.touch_cases (f : Face S A p q r) (hl : l ∈ touch S A) :
    l = line p q ∨ l = line p r ∨ l = line q r := by
  obtain ⟨h,h₁⟩ := mem_filter.mp hl
  have hline := (mem_ordinaryLines.mp h).1
  obtain ⟨_,x,y,hxy,e,h₂⟩ := mem_filter.mp h₁
  obtain ⟨_,_,hx,hy⟩ := mem_filter.mp (mem_filter.mp h₂).1
  have hx' : x ∈ l := e ▸ left_mem_line x y
  have hy' : y ∈ l := e ▸ right_mem_line x y
  have hw : p ∈ l ∧ q ∈ l ∨ p ∈ l ∧ r ∈ l ∨ q ∈ l ∧ r ∈ l := by
    rcases f.cases hx with ex|ex|ex <;> subst x <;>
      rcases f.cases hy with ey|ey|ey <;> subst y <;> first
        | exact (hxy rfl).elim
        | exact Or.inl ⟨hx',hy'⟩
        | exact Or.inl ⟨hy',hx'⟩
        | exact Or.inr (.inl ⟨hx',hy'⟩)
        | exact Or.inr (.inl ⟨hy',hx'⟩)
        | exact Or.inr (.inr ⟨hx',hy'⟩)
        | exact Or.inr (.inr ⟨hy',hx'⟩)
  rcases hw with ⟨hp,hq⟩|⟨hp,hr⟩|⟨hq,hr⟩
  · exact .inl (line_unique hline hp hq f.pq)
  · exact .inr (.inl (line_unique hline hp hr f.pr))
  · exact .inr (.inr (line_unique hline hq hr f.qr))

theorem Face.touch_bound (f : Face S A p q r) (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ho : pointsOn S (line p q) = {p,q}) (ht : Tri S (flip A p)) :
    (touch S A).card ≤ 2 := by
  have h : touch S A ⊆ {line p q, line q r} := by
    intro l hl
    have hc := (mem_ordinaryLines.mp (mem_filter.mp hl).1).2
    rw [mem_insert,mem_singleton]
    rcases f.touch_cases hl with he|he|he
    · exact .inl he
    · rw [he] at hc
      have := f.second_large hs hn ho ht
      omega
    · exact .inr he
  exact (card_le_card h).trans (card_le_two)

theorem touch_two (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    (touch S A).card ≤ 2 := by
  by_cases he : (touch S A).Nonempty
  · obtain ⟨l,hl⟩ := he
    obtain ⟨ho,h₀⟩ := mem_filter.mp hl
    obtain ⟨_,p,q,hpq,rfl,h₁⟩ := mem_filter.mp h₀
    obtain ⟨h,h'⟩ := mem_filter.mp h₁
    obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp h
    obtain ⟨r,hr,hrp,hrq,_⟩ := ht.third hp hq hpq
    have f : Face S A p q r := ⟨ht,hp,hq,hr,hpq,hrp.symm,hrq.symm⟩
    have ho' := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq
      (mem_ordinaryLines.mp ho).2.le
    rcases h' with h|h
    · exact f.touch_bound hs hn ho' (mem_filter.mp h).2.1
    exact f.cycle.swap.touch_bound hs hn (pair_reverse hpq ho') (mem_filter.mp h).2.1
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  decide

theorem guarded_touch (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ha : A ∈ guarded S) : (touch S A).card ≤ 1 := by
  obtain ⟨l,hl,h₀⟩ := mem_biUnion.mp ha
  obtain ⟨_,p,q,hpq,rfl,h⟩ := mem_filter.mp h₀
  obtain ⟨_,_,hp,hq⟩ := mem_filter.mp (mem_filter.mp h).1
  have ho := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq
    (mem_ordinaryLines.mp hl).2.le
  suffices touch S A ⊆ {line p q} by simpa using card_le_card this
  intro k hk
  obtain ⟨h₁,h₃⟩ := mem_filter.mp hk
  obtain ⟨_,x,y,hxy,rfl,h₂⟩ := mem_filter.mp h₃
  obtain ⟨_,_,hx,hy⟩ := mem_filter.mp (mem_filter.mp h₂).1
  exact mem_singleton.mpr (flanked_unique hs hn hpq ho h hx hy hxy h₁)

theorem exit_touch (ha : A ∈ broken S 0) (he : (forward S A 0).Nonempty) :
    (touch S A).card ≤ 1 := by
  obtain ⟨p,hp⟩ := he
  have ht := (mem_filter.mp ha).2
  have hg := good_of_forward hp
  have hm := (mem_filter.mp hp).1
  obtain ⟨q,hq,hqp⟩ := exists_mem_ne (show 1 < (sides S A).card by have := ht.2; omega) p
  obtain ⟨r,hr,hrp,hrq,_⟩ := ht.third hm hq hqp.symm
  have f : Face S A p q r := ⟨ht,hm,hq,hr,hqp.symm,hrp.symm,hrq.symm⟩
  suffices touch S A ⊆ {line q r} by simpa using card_le_card this
  intro l hl
  have hc := (mem_ordinaryLines.mp (mem_filter.mp hl).1).2
  rcases f.touch_cases hl with e|e|e
  · rw [e] at hc
    have := ht.adjacent_regular hm hq f.pq hg
    omega
  · rw [e] at hc
    have := ht.adjacent_regular hm hr f.pr hg
    omega
  exact mem_singleton.mpr e

end Orchard.Dual

#print axioms Orchard.Dual.touch_two
#print axioms Orchard.Dual.guarded_touch
#print axioms Orchard.Dual.exit_touch
