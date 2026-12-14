import Orchard.StarGroup
import Orchard.Torsion
import Orchard.Sylvester

/-!
# At most three real flexes

Choose a flex as the group identity when there is one. A finite set
of flexes then lies in a finite subset of the three-torsion closed
under completion. Every pair of distinct points of that subset lies on
an exact triple. A common real affine chart and Sylvester–Gallai bound
the subset by three.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

variable {C : Curve}

theorem closed_flex_bound (T : Finset (Pt C)) (hf : ∀ p ∈ T, star p p = p)
    (hc : ∀ p ∈ T, ∀ q ∈ T, star p q ∈ T) : T.card ≤ 3 := by
  obtain ⟨f, hi, hline⟩ := Homogeneous.exists_affine (fun p : ↥T => p.val.rep)
    (fun p => p.val.normal.valid) (by
      rintro p q hne ⟨c,_,he⟩
      exact hne (Subtype.ext (Pt.eq_of_scale he).symm))
  let W := univ.image f
  have hw : W.card = T.card := by
    unfold W
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe]
  have hpairs (p q : ↥T) (hpq : p ≠ q) : (pointsOn W (line (f p) (f q))).card = 3 := by
    let r : ↥T := ⟨star p.val q.val, hc _ p.property _ q.property⟩
    have hne : p.val ≠ q.val := fun he => hpq (Subtype.ext he)
    have hpr : p ≠ r := by
      intro e
      have h : p.val = star p.val q.val := congrArg Subtype.val e
      exact hne (star_injective p.val ((hf _ p.property).trans h))
    have hqr : q ≠ r := by
      intro e
      have h : q.val = star p.val q.val := congrArg Subtype.val e
      exact hne.symm (star_injective q.val ((hf _ q.property).trans
        (h.trans (star_comm _ _))))
    have ho : onLine f p q = {p,q,r} := by
      ext t
      simp only [onLine, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases hpt : p = t
      · subst t
        exact iff_of_true (left_mem_line _ _) (Or.inl rfl)
      by_cases hqt : q = t
      · subst t
        exact iff_of_true (right_mem_line _ _) (Or.inr (Or.inl rfl))
      have hp' : p.val ≠ t.val := fun e => hpt (Subtype.ext e)
      have hq' : q.val ≠ t.val := fun e => hqt (Subtype.ext e)
      rw [hline, ← star_collinear hne hp' hq', or_iff_right (Ne.symm hpt),
        or_iff_right (Ne.symm hqt)]
      exact ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
    change (pointsOn (univ.image f) _).card = 3
    rw [pointsOn_image, card_image_of_injective _ hi, ho,
      card_insert_of_notMem (by simp [hpq,hpr]), card_insert_of_notMem (by simp [hqr]),
      card_singleton]
  have hdetermined (l : Set Point) (hl : l ∈ lines W) : (pointsOn W l).card = 3 := by
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hl
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    obtain ⟨p,_,rfl⟩ := mem_image.mp (show x ∈ W from hx)
    obtain ⟨q,_,rfl⟩ := mem_image.mp (show y ∈ W from hy)
    exact hpairs p q (fun e => hne (congrArg f e))
  by_contra! ht
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < W.card by omega)
  have hl : line x y ∈ lines W := mem_image.mpr
    ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,hxy⟩, rfl⟩
  have hpos : 0 < triples W :=
    card_pos.mpr ⟨_, mem_filter.mpr ⟨hl, hdetermined _ hl⟩⟩
  obtain ⟨l,hl⟩ := card_pos.mp (ordinary_of_triple (by omega : 4 ≤ W.card) hpos)
  obtain ⟨hl, hc⟩ := mem_filter.mp hl
  have := hdetermined l hl
  omega

theorem flex_bound (hm : Medial C) (T : Finset (Pt C)) (ht : ∀ x ∈ T, star x x = x) :
    T.card ≤ 3 := by
  by_cases hne : T.Nonempty
  · obtain ⟨o, ho⟩ := hne
    let _ := asGroup o hm
    have hzero : star o o = 0 := ht o ho
    have he (x : Pt C) : star x x = x ↔ (3 : ℕ) • x = 0 := by
      rw [← completion o hm, hzero, sub_eq_iff_eq_add, three_nsmul, eq_comm (a := (0 : Pt C))]
    obtain ⟨U, hsub, hu, hcl⟩ := triple_finite_closure T (fun x hx => (he x).mp (ht x hx))
    apply (card_le_card hsub).trans
    apply closed_flex_bound U (fun x hx => (he x).mpr (hu x hx))
    intro p hp q hq
    rw [← completion o hm, hzero, zero_sub]
    exact hcl p hp q hq
  simp [not_nonempty_iff_eq_empty.mp hne]

theorem flexes_le_three (o : Pt C) (hm : Medial C) (T : Finset (Pt C)) :
    letI := asGroup o hm
    (flexes (star o o) T).card ≤ 3 := by
  let _ := asGroup o hm
  apply flex_bound hm
  intro x hx
  rw [← completion o hm]
  exact (mem_flexes.mp hx).2

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.closed_flex_bound
#print axioms Orchard.ProjectiveCubic.flex_bound
#print axioms Orchard.ProjectiveCubic.flexes_le_three
