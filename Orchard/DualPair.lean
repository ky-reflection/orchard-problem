import Orchard.DualSplit

/-!
# A dual vertex and the number of sign cells on its line

Two distinct originals give a one-dimensional space of coefficient
vectors. Its two rays have opposite sign sets. A third original on the
same primal line makes both rays fail the strict sign test.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def cross (p q : Point) : V := ⟨p.2-q.2, q.1-p.1, p.1*q.2-p.2*q.1⟩

def mask (S : Finset Point) (x : V) : Finset Point := S.filter fun p => 0 < val p x

def opposite (x : V) := mix x x 0 (-1)

variable {S : Finset Point} {p q r : Point} {x : V}

theorem val_cross (p q r : Point) :
    val r (cross p q) = (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1) := by
  dsimp [val, cross]
  ring1

@[simp] theorem cross_zero : val r (cross p q) = 0 ↔ r ∈ line p q := by
  rw [val_cross, sub_eq_zero]
  rfl

@[simp] theorem val_opposite (p : Point) (x : V) : val p (opposite x) = -val p x := by
  simp [opposite, val_mix]

theorem cross_on (p q : Point) : On {p,q} (cross p q) := by
  simp only [On,mem_insert,mem_singleton, cross_zero]
  rintro r (rfl|rfl)
  · exact left_mem_line _ _
  · exact right_mem_line _ _

theorem On.scale_cross (hx : On {p,q} x) (hpq : p ≠ q) :
    ∃ a : ℝ, ∀ r : Point, val r x = a * val r (cross p q) := by
  have hp := hx p (by simp)
  have hq := hx q (by simp)
  by_cases h : p.1 = q.1
  · have hy : q.2 ≠ p.2 := fun he => hpq (Prod.ext h he.symm)
    refine ⟨-x.x / (q.2-p.2), ?_⟩
    intro r
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hy), val_cross]
    unfold val at *
    linear_combination (q.2-r.2) * hp + (r.2-p.2) * hq
  · refine ⟨x.y / (q.1-p.1), ?_⟩
    intro r
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr (Ne.symm h)), val_cross]
    unfold val at *
    linear_combination (q.1-r.1) * hp + (r.1-p.1) * hq

theorem Strict.eq_mask {A : Finset Point} (h : Strict S A x) (ha : A ⊆ S) :
    A = mask S x := by
  ext p
  rw [mask, mem_filter]
  exact ⟨fun hp => ⟨ha hp,(h.sign (ha hp)).mp hp⟩, fun hh => (h.sign hh.1).mpr hh.2⟩

theorem strict_mask (h : ∀ p ∈ S, val p x ≠ 0) : Strict S (mask S x) x := by
  intro p hp
  rcases lt_or_gt_of_ne (h p hp) with hn | hn
  · simp [signed, mask, hp, hn.not_gt, hn]
  · simp [signed, mask, hp, hn]

theorem cells_pair_zero (hpq : p ≠ q) (h : ∃ r ∈ S, r ∈ line p q) :
    cells S {p,q} = ∅ := by
  obtain ⟨r,hr,hm⟩ := h
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨_,x,hx,hs⟩ := mem_cells.mp ha
  obtain ⟨a,h⟩ := hx.scale_cross hpq
  exact hs.ne hr (by rw [h r, cross_zero.mpr hm,mul_zero])

theorem cells_pair (hpq : p ≠ q) (hs : S.Nonempty)
    (h : ∀ r ∈ S, r ∉ line p q) : (cells S {p,q}).card = 2 := by
  let X := cross p q
  let Y := opposite X
  have hx : ∀ r ∈ S, val r X ≠ 0 := fun r hr => mt cross_zero.mp (h r hr)
  have hy : ∀ r ∈ S, val r Y ≠ 0 := fun r hr => by simpa [Y] using hx r hr
  have he : cells S {p,q} = {mask S X,mask S Y} := by
    ext A
    rw [mem_insert,mem_singleton,mem_cells]
    constructor
    · rintro ⟨ha,v,hv,hstrict⟩
      obtain ⟨a,he⟩ := hv.scale_cross hpq
      obtain ⟨r,hr⟩ := hs
      have hne : a ≠ 0 := fun he' => hstrict.ne hr (by rw [he,he',zero_mul])
      rw [hstrict.eq_mask ha]
      rcases lt_or_gt_of_ne hne with hn | hn
      · right
        ext t
        rw [mask,mask,mem_filter,mem_filter,he t,val_opposite]
        simp only [neg_pos, mul_pos_iff, hn.not_gt, hn, false_and, true_and, false_or, X]
      · left
        ext t
        rw [mask,mask,mem_filter,mem_filter,he t]
        simp only [mul_pos_iff_of_pos_left hn, X]
    · rintro (rfl|rfl)
      · exact ⟨filter_subset _ _,X,cross_on p q,strict_mask hx⟩
      · exact ⟨filter_subset _ _,Y,(cross_on p q).mix (cross_on p q) _ _,strict_mask hy⟩
  obtain ⟨r,hr⟩ := hs
  have hne : mask S X ≠ mask S Y := by
    intro hh
    have hi : 0 < val r X ↔ 0 < val r Y :=
      ((strict_mask hx).sign hr).symm.trans (hh.symm ▸ (strict_mask hy).sign hr)
    rw [show Y = opposite X from rfl, val_opposite, neg_pos] at hi
    exact (lt_or_gt_of_ne (hx r hr)).elim
      (fun h => h.not_gt (hi.mpr h)) (fun h => h.not_gt (hi.mp h))
  rw [he, card_insert_of_notMem (by simpa using hne), card_singleton]

end Orchard.Dual

#print axioms Orchard.Dual.On.scale_cross
#print axioms Orchard.Dual.cells_pair_zero
#print axioms Orchard.Dual.cells_pair
