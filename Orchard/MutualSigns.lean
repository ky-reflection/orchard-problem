import Orchard.CrossTips

/-!
# Separation in a pencil along a traced strip

A triangle gives compatible signs on its two vertices on the
pivot wall. An original in neither direction sees the same
separation from a fixed reference point at the two vertices.
Passing its own direction once reverses this separation.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {p q r x y z : Point}

def same (p q x y : Point) : Prop :=
  0 < val x (cross p q) ↔ 0 < val y (cross p q)

theorem neg_view {a : ℝ} (h : a ≠ 0) : 0 < -a ↔ ¬0 < a := by
  rw [neg_pos,not_lt]
  exact ⟨le_of_lt,fun ha => lt_of_le_of_ne ha h⟩

theorem same_swap (hx : x ∉ line p q) (hy : y ∉ line p q) :
    same p q x y ↔ same q p x y := by
  have ht (a : Point) : val a (cross q p) = -val a (cross p q) := by
    rw [val_cross,val_cross]
    ring1
  rw [same,same,ht x,ht y,neg_view (mt cross_zero.mp hx),neg_view (mt cross_zero.mp hy)]
  tauto

theorem same_vertex (hw : Weak S A (cross p q) ∨ Weak S A (opposite (cross p q)))
    (ha : x ∈ S) (hb : y ∈ S) (hx : x ∉ line p q) (hy : y ∉ line p q) :
    same p q x y ↔ (x ∈ A ↔ y ∈ A) := by
  have hu := mt cross_zero.mp hx
  have hv := mt cross_zero.mp hy
  rcases hw with hw|hw
  · rw [same,hw.sign ha hu,hw.sign hb hv]
  rw [same,hw.sign ha (by simpa only [val_opposite,neg_ne_zero] using hu),
    hw.sign hb (by simpa only [val_opposite,neg_ne_zero] using hv),
    val_opposite,val_opposite,neg_view hu,neg_view hv]
  tauto

theorem same_base {t : Point} (hs : Spans S) (hf : IsBase S p q t)
    (hpr : p ≠ r) (hl : line p r = line p t)
    (ha : x ∈ S) (hb : y ∈ S) (hx : x ∉ line p q) (hy : y ∉ line p q)
    (hx' : x ∉ line p r) (hy' : y ∉ line p r) :
    same p q x y ↔ same p r x y := by
  obtain ⟨A,h⟩ := hf
  have hw := h.tri.touches h.first h.third h.pr
  rw [← hl] at hw
  exact (same_vertex (h.tri.vertex h.first h.second h.pq) ha hb hx hy).trans
    (same_vertex (hw.ray hs hpr) ha hb hx' hy').symm

theorem opposite_view (hn : r ∉ line p q) :
    0 < val q (cross p r) ↔ ¬0 < val r (cross p q) := by
  rw [show val q (cross p r) = -val r (cross p q) by
    rw [val_cross,val_cross]; ring1,neg_view (mt cross_zero.mp hn)]

theorem same_jump (hr : r ∉ line p q) (hy : y ∉ line p q) (hz : y ∉ line p r)
    (h₁ : same p q x r ↔ same p y x r) (h₂ : same p y x q ↔ same p r x q) :
    same p q x y ↔ ¬same p r x y := by
  unfold same at *
  rw [opposite_view hz] at h₁
  rw [opposite_view hy,opposite_view hr] at h₂
  grind only

end Orchard.Dual

#print axioms Orchard.Dual.same_base
#print axioms Orchard.Dual.same_jump
