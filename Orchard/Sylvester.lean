import Orchard.Projection

/-!
# Sylvester–Gallai for a finite real affine set

Minimize positive vertical distance after one separating shear.
Two points of the minimizing line strictly to the same side of the
outside point give a smaller distance, using the line from the farther
one to that outside point. Thus exactly two points are on the line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Projection

variable {S : Finset Point} {a b E : Point} {u : ℝ}

private theorem one_each_side (hu : Set.InjOn (coord u) ↑S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (he : E ∈ S)
    (hne : residual u a b E ≠ 0)
    (hmin : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ S, residual u p q r ≠ 0 →
      |residual u a b E| ≤ |residual u p q r|) :
    Set.InjOn (fun p => decide (coord u p < coord u E)) ↑(pointsOn S (line a b)) := by
  have ht := residual_iff (show coord u a ≠ coord u b from fun eq => hab (hu ha hb eq))
  have hside (p : Point) (hp : p ∈ pointsOn S (line a b)) : coord u p ≠ coord u E := by
    obtain ⟨hp, hl⟩ := mem_pointsOn.mp hp
    exact fun eq => hne ((hu hp he eq) ▸ (ht p).mpr hl)
  have hno (p q : Point) (hp : p ∈ pointsOn S (line a b)) (hq : q ∈ pointsOn S (line a b))
      (hpq : coord u p ≠ coord u q)
      (hlt : |coord u q - coord u p| < |coord u E - coord u p|) : False := by
    have hpe := hside p hp
    obtain ⟨hp, hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hq, hql⟩ := mem_pointsOn.mp hq
    have hh := shorter hpe ((ht p).mpr hpl) ((ht q).mpr hql) hpq hne hlt
    exact (hmin p hp E he (fun eq => hpe (congrArg (coord u) eq)) q hq
      (abs_pos.mp hh.1)).not_gt hh.2
  intro p hp q hq heq
  have hh : coord u p < coord u E ↔ coord u q < coord u E := by simpa using heq
  have hp' := hside p hp
  have hq' := hside q hq
  rcases lt_trichotomy (coord u p) (coord u q) with h | h | h
  · have hx := le_abs_self (coord u E - coord u p)
    have hy := neg_le_abs (coord u E - coord u q)
    by_cases hlt : coord u q < coord u E
    · exact (hno p q hp hq h.ne (abs_lt.mpr ⟨by linarith, by linarith⟩)).elim
    · have := lt_of_le_of_ne (le_of_not_gt (mt hh.mp hlt)) hp'.symm
      exact (hno q p hq hp h.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩)).elim
  · exact hu (mem_pointsOn.mp hp).1 (mem_pointsOn.mp hq).1 h
  · have hx := le_abs_self (coord u E - coord u q)
    have hy := neg_le_abs (coord u E - coord u p)
    by_cases hlt : coord u p < coord u E
    · exact (hno q p hq hp h.ne (abs_lt.mpr ⟨by linarith, by linarith⟩)).elim
    · have := lt_of_le_of_ne (le_of_not_gt (mt hh.mpr hlt)) hq'.symm
      exact (hno p q hp hq h.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩)).elim

theorem ordinary_of_noncollinear (ha : a ∈ S) (hb : b ∈ S) (he : E ∈ S)
    (hab : a ≠ b) (hout : E ∉ line a b) : 0 < (ordinaryLines S).card := by
  obtain ⟨u, hu⟩ := separating S
  let d := fun t : (Point × Point) × Point => residual u t.1.1 t.1.2 t.2
  let F := (S.offDiag ×ˢ S).filter fun t => d t ≠ 0
  have hne : F.Nonempty := by
    have h₀ : coord u a ≠ coord u b := fun eq => hab (hu ha hb eq)
    exact ⟨((a,b),E), mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hab⟩, he⟩,
      mt (residual_iff h₀ E).mp hout⟩⟩
  obtain ⟨⟨⟨p,q⟩,r⟩, hmem, hmin⟩ := F.exists_min_image (fun t => |d t|) hne
  obtain ⟨hm, hn⟩ := mem_filter.mp hmem
  obtain ⟨hpq, hr⟩ := mem_product.mp hm
  obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp hpq
  have hinj := one_each_side hu hp hq hpq hr hn (fun x hx y hy hxy z hz hxyz =>
    hmin ((x,y),z) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,hz⟩,hxyz⟩))
  have hle : (pointsOn S (line p q)).card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
  have hge : 1 < (pointsOn S (line p q)).card := one_lt_card.mpr
    ⟨p, mem_pointsOn.mpr ⟨hp,left_mem_line _ _⟩, q,
      mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩, hpq⟩
  rw [show (univ : Finset Bool).card = 2 by decide] at hle
  exact card_pos.mpr ⟨line p q, mem_ordinaryLines.mpr ⟨⟨_,_,hpq,rfl⟩, by omega⟩⟩

theorem ordinary_of_triple (hn : 4 ≤ S.card) (ht : 0 < triples S) :
    0 < (ordinaryLines S).card := by
  obtain ⟨l, hl⟩ := card_pos.mp ht
  have ⟨hi,hc⟩ := mem_tripleLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  have hnot : ¬ S ⊆ pointsOn S l := fun h => by have := card_le_card h; omega
  obtain ⟨r,hr,hout⟩ := not_subset.mp hnot
  obtain ⟨hp,hp'⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hq'⟩ := mem_pointsOn.mp hq
  apply ordinary_of_noncollinear hp hq hr hpq
  rw [← line_unique hi hp' hq' hpq]
  exact fun h => hout (mem_pointsOn.mpr ⟨hr,h⟩)

end Orchard

#print axioms Orchard.ordinary_of_noncollinear
#print axioms Orchard.ordinary_of_triple
