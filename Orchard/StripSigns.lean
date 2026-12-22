import Orchard.CrossInterior

/-!
# Relative signs at the vertices of a traced triangle

For a pair of originals away from the vertices of a face, agreement
of signs at one vertex is equivalent to agreement at the other.
At three vertices on one support the three corresponding comparisons
have odd parity.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual
open RealRows (Regular)

def Agree (x : V) (a b : Point) : Prop := 0 < val a x ↔ 0 < val b x

namespace Agree

variable {S A : Finset Point} {a b p q r t c : Point} {x y : V}

theorem chain (x : V) (a b c : Point) :
    Agree x a c ↔ (Agree x a b ↔ Agree x b c) := by
  unfold Agree
  tauto

theorem reverse (x : V) (a b : Point) : Agree x a b ↔ Agree x b a := iff_comm

private theorem opp (ha : val a x ≠ 0) (hb : val b x ≠ 0) :
    Agree (opposite x) a b ↔ Agree x a b := by
  simp only [Agree,val_opposite,neg_pos]
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k <;>
    simp [h,k,h.not_gt,k.not_gt]

theorem corner (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hne : p ≠ q) (ha : a ∈ S) (hb : b ∈ S)
    (ha' : a ∉ line p q) (hb' : b ∉ line p q) :
    Agree (cross p q) a b ↔ (a ∈ A ↔ b ∈ A) := by
  have ha₁ : val a (cross p q) ≠ 0 := mt cross_zero.mp ha'
  have hb₁ : val b (cross p q) ≠ 0 := mt cross_zero.mp hb'
  rcases h.vertex hp hq hne with hw|hw
  · rw [hw.sign ha ha₁,hw.sign hb hb₁]
    rfl
  rw [← opp ha₁ hb₁,hw.sign ha (by rwa [val_opposite,neg_ne_zero]),
    hw.sign hb (by rwa [val_opposite,neg_ne_zero])]
  rfl

theorem edge (h : IsBase S p q r) (ha : a ∈ S) (hb : b ∈ S)
    (ha₁ : a ∉ line p q) (hb₁ : b ∉ line p q)
    (ha₂ : a ∉ line p r) (hb₂ : b ∉ line p r) :
    Agree (cross p q) a b ↔ Agree (cross p r) a b := by
  obtain ⟨A,h⟩ := h
  exact (corner h.tri h.first h.second h.pq ha hb ha₁ hb₁).trans
    (corner h.tri h.first h.third h.pr ha hb ha₂ hb₂).symm

theorem on_line (h : Regular S p q r) (ha : a ∉ line p q) (hb : b ∉ line p q) :
    Agree (cross p q) a b ↔ Agree (cross p r) a b := by
  have hx : On {p,r} (cross p q) := by
    intro t ht
    rw [cross_zero]
    rcases mem_insert.mp ht with rfl|ht
    · exact left_mem_line _ _
    rw [mem_singleton.mp ht]
    exact h.col
  obtain ⟨k,hk⟩ := hx.scale_cross h.pr
  have ha₁ : val a (cross p q) ≠ 0 := mt cross_zero.mp ha
  have hb₁ : val b (cross p q) ≠ 0 := mt cross_zero.mp hb
  have hn : k ≠ 0 := by intro he; rw [hk,he,zero_mul] at ha₁; contradiction
  have ha₂ : val a (cross p r) ≠ 0 := by intro he; rw [hk,he,mul_zero] at ha₁; contradiction
  have hb₂ : val b (cross p r) ≠ 0 := by intro he; rw [hk,he,mul_zero] at hb₁; contradiction
  unfold Agree
  rw [hk,hk]
  rcases lt_or_gt_of_ne hn with h|h
  · simp only [mul_pos_iff,h,h.not_gt,false_and,true_and,false_or]
    rcases lt_or_gt_of_ne ha₂ with e|e <;> rcases lt_or_gt_of_ne hb₂ with f|f <;>
      simp [e,f,e.not_gt,f.not_gt]
  rw [mul_pos_iff_of_pos_left h,mul_pos_iff_of_pos_left h]

theorem along (h : Regular S p a b) (hx : val p x = 0) (hy : val p y = 0)
    (ha : val a x ≠ 0) (ha' : val a y ≠ 0) (hb' : val b y ≠ 0) :
    Agree x a b ↔ Agree y a b := by
  by_cases he : 0 < val a x ↔ 0 < val a y
  · have he' := same_direction hx hy h.pq h.col ha he ha'
    unfold Agree
    rw [he,he']
  rw [← opp ha' hb']
  have hy' : val p (opposite y) = 0 := by rw [val_opposite,hy,neg_zero]
  have ha'' : val a (opposite y) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
  have he' : 0 < val a x ↔ 0 < val a (opposite y) := by
    rw [val_opposite,neg_pos]
    rcases lt_or_gt_of_ne ha' with h|h <;> have := h.not_gt <;> tauto
  have he'' := same_direction hx hy' h.pq h.col ha he' ha''
  unfold Agree
  rw [he',he'']

theorem anti (p q r : Point) : val r (cross p q) = -val q (cross p r) := by
  rw [val_cross,val_cross]
  ring1

theorem skew (h : r ∉ line p q) : q ∉ line p r := by
  have := mt cross_zero.mp h
  rwa [anti,neg_eq_zero,cross_zero] at this

theorem cycle (h₁ : t ∉ line p r) (h₂ : t ∉ line p c) (h₃ : c ∉ line p r) :
    ¬ (Agree (cross p c) r t ↔ (Agree (cross p r) c t ↔ Agree (cross p t) c r)) := by
  have neg {a b : Point} (h : a ∉ line p b) :
      0 < val b (cross p a) ↔ ¬ 0 < val a (cross p b) := by
    rw [anti,neg_pos]
    rcases lt_or_gt_of_ne (mt cross_zero.mp h) with e|e <;> simp [e,e.not_gt]
  unfold Agree
  rw [neg h₃,neg h₂,neg h₁]
  tauto

end Agree
end Orchard.Dual

#print axioms Orchard.Dual.Agree.edge
#print axioms Orchard.Dual.Agree.on_line
#print axioms Orchard.Dual.Agree.along
#print axioms Orchard.Dual.Agree.cycle
