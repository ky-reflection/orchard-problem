import Orchard.QuadRim
import Orchard.DualTouch

/-!
# When the lateral sector needs to share its allowance

In a square of sectors with one nontriangle, a lateral triangle
can be counted at a second ordinary crossing only if the other end
of its side on the nontriangle is ordinary and its base has a
triangular neighbour.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {p q x : Point}

theorem touch_adjacent (ho : pointsOn S (line p q) = {p,q})
    (ht : line p q ∈ touch S A) : Tri S (flip A p) ∨ Tri S (flip A q) := by
  obtain ⟨_,h₀⟩ := mem_filter.mp ht
  obtain ⟨_,u,v,huv,hline,h₁⟩ := mem_filter.mp h₀
  obtain ⟨ha,hb⟩ := mem_filter.mp h₁
  obtain ⟨_,_,hu,hv⟩ := mem_filter.mp ha
  have h (z : Point) (hz : z ∈ sides S A) (hl : z ∈ line u v) : z = p ∨ z = q := by
    have he := mem_pointsOn.mpr ⟨sides_subset _ _ hz,hl⟩
    rwa [hline,ho,mem_insert,mem_singleton] at he
  rcases hb with hf|hf
  · rcases h u hu (left_mem_line u v) with e|e
    · exact .inl (by rw [← e]; exact (mem_filter.mp hf).2.1)
    exact .inr (by rw [← e]; exact (mem_filter.mp hf).2.1)
  rcases h v hv (right_mem_line u v) with e|e
  · exact .inl (by rw [← e]; exact (mem_filter.mp hf).2.1)
  exact .inr (by rw [← e]; exact (mem_filter.mp hf).2.1)

theorem one_bank (hs : Spans S) (hn : maxLine S + 4 < S.card) (f : Face S A x p q)
    (ho : pointsOn S (line p q) = {p,q}) (hnp : ¬ Tri S (flip A p)) (htq : Tri S (flip A q))
    (he : ¬ PayingSide S A p q) : (touch S A).card ≤ 1 := by
  suffices touch S A ⊆ {line p q} by simpa using card_le_card this
  intro l hl
  have hc := (mem_ordinaryLines.mp (mem_filter.mp hl).1).2
  rcases f.cycle.touch_cases hl with h|h|h
  · exact mem_singleton.mpr h
  · subst l
    have ho' := corner_pair (sides_subset _ _ f.second) (sides_subset _ _ f.first) f.pq.symm hc.le
    exact (he (.inr ⟨x,f,ho',(touch_adjacent ho' hl).resolve_left hnp⟩)).elim
  subst l
  have := f.cycle.cycle.swap.second_large hs hn (pair_reverse f.qr ho) htq
  omega

theorem exit_no_high (f : Face S A x p q) (ho : pointsOn S (line p q) = {p,q})
    (he : Good S (flip A x)) : NoHigh S A := by
  have hp := f.tri.adjacent_regular f.first f.second f.pq he
  have hq := f.tri.adjacent_regular f.first f.third f.pr he
  have hpq : (pointsOn S (line p q)).card = 2 := by simp [ho,f.qr]
  have symm (u v : Point) (h : u ≠ v) : line u v = line v u :=
    line_unique ⟨u,v,h,rfl⟩ (right_mem_line _ _) (left_mem_line _ _) h.symm
  intro u hu v hv huv
  rcases f.cases hu with e|e|e <;> subst u <;> rcases f.cases hv with e'|e'|e' <;> subst v
  all_goals first | exact (huv rfl).elim | omega | (rw [symm _ _ huv]; omega)

theorem sector_flip_tri (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ corners S p q) (ht : Tri S (flip A p)) : flip A p ∈ corners S p q := by
  obtain ⟨_,h,hp,hq⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ht.1,ht,flip_side hp,h.ordinary_side hp hq hpq ho⟩

theorem corners_swap (ha : A ∈ corners S p q) : A ∈ corners S q p := by
  obtain ⟨hc,ht,hp,hq⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hc,ht,hq,hp⟩

theorem interior_swap (ha : A ∈ interiorCorners S p q) : A ∈ interiorCorners S q p := by
  obtain ⟨hc,h⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨corners_swap hc,h⟩

end Orchard.Dual

#print axioms Orchard.Dual.touch_adjacent
#print axioms Orchard.Dual.one_bank
#print axioms Orchard.Dual.exit_no_high
