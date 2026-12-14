import Orchard.DualCorners

/-!
# Counting triangles by high-line incidences

At a fixed multiple point and on a fixed support there are at most
eight incident triangles on the antipodal lift. The other named
support used to recover the signs need not be a side of the triangle.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {p q r : Point} {l : Set Point} {x : V}

def atVertex (S : Finset Point) (p : Point) (l : Set Point) :=
  (chambers S).filter fun A => Tri S A ∧ p ∈ sides S A ∧
    ∃ t ∈ sides S A, p ≠ t ∧ line p t = l

theorem oriented_ray (hw : Weak S A x) (hp : val p x = 0) (hq : val q x = 0)
    (hne : p ≠ q) (hr : val r x ≠ 0) :
    Weak S A (cross p q) ∨ Weak S A (opposite (cross p q)) := by
  have hon : On {p,q} x := by
    intro t ht
    rcases mem_insert.mp ht with rfl|he
    · exact hp
    · rwa [mem_singleton.mp he]
  obtain ⟨a,ha⟩ := hon.scale_cross hne
  have hn : a ≠ 0 := fun he => hr (by rw [ha,he,zero_mul])
  have he (t : Point) : signed A t x = a * signed A t (cross p q) := by
    unfold signed
    rw [ha]; split <;> simp
  rcases lt_or_gt_of_ne hn with h|h
  · right
    intro t ht
    have hh := hw t ht
    rw [he] at hh
    rw [opposite,signed_mix,zero_mul,zero_add,neg_one_mul,neg_nonneg]
    exact nonpos_of_mul_nonneg_right hh h
  · left
    intro t ht
    have hh := hw t ht
    rw [he] at hh
    exact nonneg_of_mul_nonneg_right hh h

theorem vertex_ray (ha : A ∈ atVertex S p (line p q)) (hne : p ≠ q) :
    Weak S A (cross p q) ∨ Weak S A (opposite (cross p q)) := by
  obtain ⟨_,ht,hp,t,hs,hpt,he⟩ := mem_filter.mp ha
  have hq : q ∈ line p t := he.symm ▸ right_mem_line _ _
  have hm : (p.1,p.2+1) ∉ line p t ∨ (p.1+1,p.2) ∉ line p t := by
    by_contra! h
    apply hpt
    apply Prod.ext
    · have h₁ := h.1
      simp [Collinear] at h₁
      exact (sub_eq_zero.mp h₁).symm
    · have h₁ := h.2
      simp [Collinear] at h₁
      exact (sub_eq_zero.mp h₁.symm).symm
  obtain ⟨r,hr⟩ : ∃ r, r ∉ line p t := hm.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have hp' := cross_zero.mpr (left_mem_line p t)
  have hq' := cross_zero.mpr hq
  have hr' := mt cross_zero.mp hr
  rcases ht.vertex hp hs hpt with hw|hw
  · exact oriented_ray hw hp' hq' hne hr'
  · exact oriented_ray hw (by rw [val_opposite,hp',neg_zero])
      (by rw [val_opposite,hq',neg_zero]) hne (by rwa [val_opposite,neg_ne_zero])

theorem atVertex_le (hl : l ∈ lines S) (hp : p ∈ pointsOn S l) :
    (atVertex S p l).card ≤ 8 := by
  obtain ⟨hi,hc⟩ := mem_lines.mp hl
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by
    rw [card_erase_of_mem hp]; omega)
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨hqs,hql⟩ := mem_pointsOn.mp hq
  have he := line_unique hi (mem_pointsOn.mp hp).2 hql hne.symm
  subst l
  have hi' : Set.InjOn (cornerCode S p q)
      (↑(atVertex S p (line p q)) : Set (Finset Point)) := by
    intro A ha B hb he
    have hv := vertex_ray ha hne.symm
    have hw := vertex_ray hb hne.symm
    obtain ⟨ha,_,hpa,_⟩ := mem_filter.mp ha
    obtain ⟨hb,_,hpb,_⟩ := mem_filter.mp hb
    have he' : (p ∈ A ↔ p ∈ B) ∧ (q ∈ A ↔ q ∈ B) ∧
        (Weak S A (cross p q) ↔ Weak S B (cross p q)) := by
      simpa only [cornerCode,Prod.mk.injEq,decide_eq_decide] using he
    obtain ⟨hep,heq,hew⟩ := he'
    ext r
    by_cases hr : r ∈ S
    · by_cases he : r = p
      · subst r; exact hep
      by_cases h : r ∈ line p q
      · exact wall_sign ha hb hpa hpb hqs hne.symm heq hr he h
      have hne' : val r (cross p q) ≠ 0 := mt cross_zero.mp h
      by_cases hs : Weak S A (cross p q)
      · exact (hs.sign hr hne').trans ((hew.mp hs).sign hr hne').symm
      have hw' : val r (opposite (cross p q)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
      exact ((hv.resolve_left hs).sign hr hw').trans
        ((hw.resolve_left (mt hew.mpr hs)).sign hr hw').symm
    exact iff_of_false (fun h => hr ((mem_chambers.mp ha).1 h))
      (fun h => hr ((mem_chambers.mp hb).1 h))
  have hu : (atVertex S p (line p q)).card ≤ (univ : Finset (Bool × Bool × Bool)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi'
  rwa [show (univ : Finset (Bool × Bool × Bool)).card = 8 by decide] at hu

end Orchard.Dual

#print axioms Orchard.Dual.vertex_ray
#print axioms Orchard.Dual.atVertex_le
