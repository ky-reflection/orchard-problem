import Orchard.PencilDiscriminant
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Horizontal crossings of a sextic

Four positive samples separated by three nonpositive samples force
six distinct crossings of every sufficiently small positive level.
A sextic with nonpositive coefficient of degree six would need a
seventh crossing. This argument also covers a zero touched without
a sign change, without counting roots with multiplicity.
-/

noncomputable section
open scoped Classical
open Filter Polynomial

namespace Orchard.PencilCrossings

variable {p : Polynomial ℝ} {a b : ℝ}

def before (p : Polynomial ℝ) (a : ℝ) :=
  (p.roots.toFinset.filter fun t => t < a).card

theorem bound (p : Polynomial ℝ) (a : ℝ) : before p a ≤ p.natDegree :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' p))

theorem increase (hp : p ≠ 0) (hab : a < b)
    (h : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    before p a < before p b := by
  have hc : ContinuousOn p.eval (Set.Icc a b) := p.differentiable.continuous.continuousOn
  have he : 0 ∈ p.eval '' Set.Ioo a b := by
    rcases h with h|h
    · exact intermediate_value_Ioo hab.le hc h
    exact intermediate_value_Ioo' hab.le hc ⟨h.2,h.1⟩
  obtain ⟨t,ht,hz⟩ := he
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu,hu'.trans hab⟩
  intro hsub
  have hm := hsub (Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz),ht.2⟩)
  exact ht.1.not_ge (Finset.mem_filter.mp hm).2.le

theorem impossible (hd : p.natDegree ≤ 6) (hc : p.coeff 6 ≤ 0)
    {x y z w r s t : ℝ} (h₁ : x < r) (h₂ : r < y) (h₃ : y < s)
    (h₄ : s < z) (h₅ : z < t) (h₆ : t < w)
    (hx : 0 < p.eval x) (hy : 0 < p.eval y) (hz : 0 < p.eval z) (hw : 0 < p.eval w)
    (hr : p.eval r < 0) (hs : p.eval s < 0) (ht : p.eval t < 0) : False := by
  have hp : p ≠ 0 := by rintro rfl; simp at hx
  have hx₁ := increase hp h₁ (.inr ⟨hx,hr⟩)
  have hx₂ := increase hp h₂ (.inl ⟨hr,hy⟩)
  have hx₃ := increase hp h₃ (.inr ⟨hy,hs⟩)
  have hx₄ := increase hp h₄ (.inl ⟨hs,hz⟩)
  have hx₅ := increase hp h₅ (.inr ⟨hz,ht⟩)
  have hx₆ := increase hp h₆ (.inl ⟨ht,hw⟩)
  have he : p.natDegree = 6 := by have := bound p w; omega
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hl : p.leadingCoeff ≤ 0 := by rwa [leadingCoeff,he]
  have hh := tendsto_atBot_of_leadingCoeff_nonpos hdeg hl
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop w).and (hh.eventually_lt_atBot 0)).exists
  have hx₇ := increase hp hu (.inr ⟨hw,hu'⟩)
  have := bound p u
  omega

theorem separated (hd : p.natDegree ≤ 6) (hc : p.coeff 6 ≤ 0)
    {x y z w r s t : ℝ} (h₁ : x < r) (h₂ : r < y) (h₃ : y < s)
    (h₄ : s < z) (h₅ : z < t) (h₆ : t < w)
    (hx : 0 < p.eval x) (hy : 0 < p.eval y) (hz : 0 < p.eval z) (hw : 0 < p.eval w)
    (hr : p.eval r ≤ 0) (hs : p.eval s ≤ 0) (ht : p.eval t ≤ 0) : False := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (lt_min hx hy) (lt_min hz hw))
  obtain ⟨hxy,hzw⟩ := lt_min_iff.mp hε'
  have hd' : (p-C ε).natDegree ≤ 6 :=
    (natDegree_sub_le _ _).trans (max_le hd (by simp))
  have hc' : (p-C ε).coeff 6 ≤ 0 := by simpa using hc
  apply impossible hd' hc' h₁ h₂ h₃ h₄ h₅ h₆
  all_goals rw [eval_sub,eval_C]
  · exact sub_pos.mpr (lt_min_iff.mp hxy).1
  · exact sub_pos.mpr (lt_min_iff.mp hxy).2
  · exact sub_pos.mpr (lt_min_iff.mp hzw).1
  · exact sub_pos.mpr (lt_min_iff.mp hzw).2
  · exact sub_neg.mpr (hr.trans_lt hε)
  · exact sub_neg.mpr (hs.trans_lt hε)
  exact sub_neg.mpr (ht.trans_lt hε)

end Orchard.PencilCrossings

#print axioms Orchard.PencilCrossings.increase
#print axioms Orchard.PencilCrossings.separated
