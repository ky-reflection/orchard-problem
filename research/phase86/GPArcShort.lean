import research.phase86.GPArcBands

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section
variable {ι : Type*} {F : Finset (Finset Point)} {n v l M A P : ℕ}
variable (w : ParamRanking F n v l M) (a : Family ι) (B g : ℕ)

def brief := (calm w a B).filter (fun e => (visits w a B e).card < g)
def long := (calm w a B).filter (fun e => ¬ (visits w a B e).card < g)

namespace Witness
variable {w a B g} (h : Witness w a A P)
include h

theorem bucket_cost (i b : ℕ) :
    (((brief w a B g).filter (fun e => a.left e = i)).filter
      (fun e => bucket w a B e = b)).card ≤ g * P := by
  let U := ((brief w a B g).filter (fun e => a.left e = i)).filter
      (fun e => bucket w a B e = b)
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz,hmax⟩ := exists_max_image U a.right hn
    obtain ⟨hz₁,hb⟩ := mem_filter.mp hz
    obtain ⟨hz₂,hi⟩ := mem_filter.mp hz₁
    have hz' := (mem_filter.mp hz₂).2
    apply le_trans _ (Nat.mul_le_mul_right P hz'.le)
    apply pay_const U (visits w a B z) a.right
    · intro e he
      have hle := hmax e he
      obtain ⟨he₁,hb'⟩ := mem_filter.mp he
      obtain ⟨he₂,hi'⟩ := mem_filter.mp he₁
      have ha := (mem_filter.mp he₂).1
      have hx := (mem_filter.mp ha).1
      have eq : bottom w a B z = bottom w a B e := by unfold bottom; rw [hb,hb',hi,hi']
      refine mem_filter.mpr ⟨mem_range.mpr (h.last e hx).1,?_,hle,?_⟩
      · rw [hi,← hi']; exact (h.ordered e hx).le
      · rw [eq]; exact h.end_close ha
    · intro j _
      apply le_trans _ (h.pairs i j)
      apply card_le_card
      intro e he
      obtain ⟨he,hj⟩ := mem_filter.mp he
      obtain ⟨he,hi'⟩ := mem_filter.mp (mem_filter.mp he).1
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,hi',hj⟩
  · change U.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

theorem start_cost (i : ℕ) :
    ((brief w a B g).filter (fun e => a.left e = i)).card ≤
      (w.width i / B + 1) * (g*P) := by
  rw [← card_range (w.width i / B + 1)]
  apply pay_const _ _ (bucket w a B)
  · intro e he
    obtain ⟨he,hi⟩ := mem_filter.mp he
    have hx := (mem_filter.mp (mem_filter.mp he).1).1
    have hr := (h.first e hx).2.2
    unfold bucket
    subst i
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · exact fun b _ => h.bucket_cost i b

theorem cheap (hg : 1 ≤ g) :
    (brief w a (g^2) g).card * g ≤ (v + n*g^2)*P := by
  have sub (e) (he : e ∈ brief w a (g^2) g) : a.left e ∈ range n :=
    mem_range.mpr (h.first e (mem_filter.mp (mem_filter.mp he).1).1).1
  have h₁ := pay _ _ _ (fun i => (w.width i / g^2 + 1)*(g*P)) sub
    (fun i _ => h.start_cost i)
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_one] at h₁
  have hz : 0 < g^2 := one_le_pow₀ hg
  have h₂ := sum_div_le_div_sum (range n) w.width hz
  have h₃ := (Nat.mul_le_mul_right (g^2) (h₂.trans (Nat.div_le_div_right w.volume))).trans
    (Nat.div_mul_le_self v (g^2))
  apply (Nat.mul_le_mul_right g h₁).trans
  calc
    _ = (((∑ i ∈ range n, w.width i / g^2)*g^2) + n*g^2)*P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right h₃ _)

theorem slow (hB : 1 ≤ B) :
    (long w a B g).card * g ≤ (v + 7*n*B)*A := by
  have h₁ := sum_le_sum (s := long w a B g) (f := fun _ => g)
      (g := fun e => (visits w a B e).card) (fun _ he => le_of_not_gt (mem_filter.mp he).2)
  rw [sum_const,smul_eq_mul] at h₁
  exact h₁.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans (h.visit_total hB))

theorem sweep (hg : 1 ≤ g) :
    a.arcs.card*g^2 ≤ M*A + (v + 7*n*g^2)*A*g + (v + n*g^2)*P*g := by
  have h₁ := h.shifted (g^2)
  have h₂ := Nat.mul_le_mul_right g (h.slow (g := g) (B := g^2) (one_le_pow₀ hg))
  have h₃ := Nat.mul_le_mul_right g (h.cheap hg)
  have h₄ : (brief w a (g^2) g).card + (long w a (g^2) g).card = (calm w a (g^2)).card :=
    card_filter_add_card_filter_not (fun e => (visits w a (g^2) e).card < g)
  have h₅ : (shifts w a (g^2)).card + (calm w a (g^2)).card = a.arcs.card := by
    unfold shifts calm
    simpa only [not_le] using card_filter_add_card_filter_not
      (s := a.arcs) (fun e => g^2 ≤ (stamps w a e).card)
  rw [← h₅,← h₄]
  linarith only [h₁,h₂,h₃]

end Witness
#print axioms Witness.bucket_cost
#print axioms Witness.start_cost
#print axioms Witness.cheap
#print axioms Witness.slow
#print axioms Witness.sweep
end
end OrchardAudit86.GP.Arc
