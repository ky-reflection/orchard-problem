import research.phase86.Geometry

/-! Phase 8.6 §2.1. Circular neighbors in a real affine chart of a projective
line. The cut may lie in a gap. The second alternative explicitly allows the
gap containing infinity. -/
open Finset
namespace OrchardAudit86.PoleStep

def Neighbors (X : Finset ℝ) (u v : ℝ) : Prop :=
  u ∈ X ∧ v ∈ X ∧ u ≠ v ∧
    ((∀ z ∈ X, 0 ≤ (z-u)*(z-v)) ∨ (∀ z ∈ X, (z-u)*(z-v) ≤ 0))

def Side (X : Finset ℝ) (u v : ℝ) (s : Bool) : Prop :=
  ∀ z ∈ X, if s then 0 ≤ (z-v)*(z-u)*(v-u) else (z-v)*(z-u)*(v-u) ≤ 0

variable {X : Finset ℝ} {u v w t : ℝ}

theorem Neighbors.symm (h : Neighbors X u v) : Neighbors X v u := by
  refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
  rcases h.2.2.2 with h|h
  · exact .inl (fun z hz => by rw [mul_comm]; exact h z hz)
  · exact .inr (fun z hz => by rw [mul_comm]; exact h z hz)

theorem Neighbors.side (h : Neighbors X u v) : ∃ s : Bool, Side X u v s := by
  rcases h.2.2.2 with h|h
  · rcases le_total u v with he|he
    · refine ⟨true, fun z hz => ?_⟩
      simp only [ite_true]
      rw [mul_comm (z-v)]
      exact mul_nonneg (h z hz) (sub_nonneg.mpr he)
    · refine ⟨false, fun z hz => ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [mul_comm (z-v)]
      exact mul_nonpos_of_nonneg_of_nonpos (h z hz) (sub_nonpos.mpr he)
  · rcases le_total u v with he|he
    · refine ⟨false, fun z hz => ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [mul_comm (z-v)]
      exact mul_nonpos_of_nonpos_of_nonneg (h z hz) (sub_nonneg.mpr he)
    · refine ⟨true, fun z hz => ?_⟩
      simp only [ite_true]
      rw [mul_comm (z-v)]
      exact mul_nonneg_of_nonpos_of_nonpos (h z hz) (sub_nonpos.mpr he)

theorem side_unique (hv : Neighbors X u v) (hw : Neighbors X u w)
    {s : Bool} (h : Side X u v s) (h' : Side X u w s) : v = w := by
  have a := h w hw.2.1
  have b := h' v hv.2.1
  have he : (w-v)*(w-u)*(v-u) = 0 := by
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at a b <;>
      nlinarith only [a,b]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hv.2.2.1.symm))).resolve_right
      (sub_ne_zero.mpr hw.2.2.1.symm))).symm

theorem third_neighbor (hv : Neighbors X u v) (hw : Neighbors X u w)
    (hn : v ≠ w) (ht : Neighbors X u t) : t = v ∨ t = w := by
  obtain ⟨a,ha⟩ := hv.side
  obtain ⟨b,hb⟩ := hw.side
  obtain ⟨c,hc⟩ := ht.side
  by_cases eq : c = a
  · subst c
    exact .inl (side_unique ht hv hc ha)
  by_cases eq' : c = b
  · subst c
    exact .inr (side_unique ht hw hc hb)
  have hab : a = b := by cases a <;> cases b <;> cases c <;> simp_all
  subst b
  exact (hn (side_unique hv hw ha hb)).elim

structure Window (X : Finset ℝ) (p : ℝ) where
  l₂ : ℝ
  l : ℝ
  r : ℝ
  r₂ : ℝ
  e₁ : Neighbors X l₂ l
  e₂ : Neighbors X l p
  e₃ : Neighbors X p r
  e₄ : Neighbors X r r₂
  lback : l₂ ≠ p
  turn : l ≠ r
  rback : r₂ ≠ p

namespace Window
variable {p : ℝ}

def rev (w : Window X p) : Window X p :=
  ⟨w.r₂,w.r,w.l,w.l₂,w.e₄.symm,w.e₃.symm,w.e₂.symm,w.e₁.symm,
    w.rback,w.turn.symm,w.lback⟩

theorem align (a b : Window X p) (hl : b.l = a.l) :
    b.l₂ = a.l₂ ∧ b.r = a.r ∧ b.r₂ = a.r₂ := by
  have hr : b.r = a.r :=
    (third_neighbor a.e₂.symm a.e₃ a.turn b.e₃).resolve_left (by rw [← hl]; exact b.turn.symm)
  have hl₂ : b.l₂ = a.l₂ :=
    (third_neighbor a.e₁.symm a.e₂ a.lback (hl ▸ b.e₁.symm)).resolve_right b.lback
  have hr₂ : b.r₂ = a.r₂ :=
    (third_neighbor a.e₄ a.e₃.symm a.rback (hr ▸ b.e₄)).resolve_right b.rback
  exact ⟨hl₂,hr,hr₂⟩

theorem align_or_reverse (a b : Window X p) : b.l = a.l ∨ b.l = a.rev.l :=
  third_neighbor a.e₂.symm a.e₃ a.turn b.e₂.symm

end Window

#print axioms Neighbors.symm
#print axioms Neighbors.side
#print axioms side_unique
#print axioms third_neighbor
#print axioms Window.align
#print axioms Window.align_or_reverse
end OrchardAudit86.PoleStep
