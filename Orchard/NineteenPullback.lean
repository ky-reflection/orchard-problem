import Orchard.NineteenModel

/-!
# Pulling back exterior incidences to the canonical homogeneous coordinates

An exterior point can pull back to a point at infinity. The incidence
proof uses only a nonzero representative and the equations of chords.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen.Model

open Homogeneous

variable (A : Model) {t : ℝ}

/-- The homogeneous representative of an exterior point witnesses all
incidences with spanned lines in the canonical coordinates. -/
def Pullback (t : ℝ) : Prop :=
  ∀ p ∉ A.set, ∃ x : Homogeneous, x.Valid ∧
    ∀ i j, p ∈ line (A.pt i) (A.pt j) →
      det (lift (point t i)) (lift (point t j)) x = 0

variable (ht : cubic t = 0)
include ht

theorem edge_vanishes (e : Fin 15) (x : Homogeneous)
    (h : det (lift (point t (edge e).1)) (lift (point t (edge e).2)) x = 0) :
    vanishes x ((equation e).eval t) := by
  simp only [vanishes, equation, Seed.eval, Coeff.eval_sub, Coeff.eval_mul ht]
  simp only [point, det, lift] at h
  linear_combination h

theorem base_vanishes (b : Fin 52) (x : Homogeneous)
    (h : det (lift (point t (base b).1)) (lift (point t (base b).2)) x = 0) :
    vanishes x ((baseEquation b).eval t) := by
  simp only [vanishes, baseEquation, Seed.eval, Coeff.eval_sub, Coeff.eval_mul ht]
  simp only [point, det, lift] at h
  linear_combination h

theorem exterior (h : A.Pullback t) (p : Point) (hp : p ∉ A.set) :
    (incidentLines A.set p 2).card ≤ 3 ∧
      (2 ≤ (incidentLines A.set p 2).card → incidentLines A.set p 3 = ∅) := by
  obtain ⟨x, hx, hline⟩ := h p hp
  have heq (e : Fin 15) (he : e ∈ A.meeting p) : vanishes x ((equation e).eval t) :=
    edge_vanishes ht e x (hline _ _ (mem_filter.mp he).2)
  have hc := A.ordinary_le p
  by_cases htwo : 1 < (A.meeting p).card
  · obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp htwo
    have hd := A.apart hp hne he hf
    constructor
    · have hsub : A.meeting p ⊆ possible e f := by
        intro g hg
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hn
        apply Coeff.eval_ne_zero ht hn
        rw [volume_eval ht]
        exact common_vanishing hx (heq e he) (heq f hf) (heq g hg)
      apply (hc.trans (card_le_card hsub)).trans
      apply possible_checked e f hne
      exact fun h' => hd.2.2.2 (h'.1.trans h'.2.symm)
    · intro _
      apply eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨hl', hp'⟩ := mem_filter.mp hl
      obtain ⟨b, rfl⟩ := A.base_of_triple hl'
      have hb := base_vanishes ht b x (hline _ _ hp')
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mixed_impossible ht hx hlt hd (heq e he) (heq f hf) b hb
      · exact mixed_impossible ht hx hgt (A.apart hp hne.symm hf he) (heq f hf) (heq e he) b hb
  · exact ⟨by omega, fun _ => by omega⟩

theorem profile (h : A.Pullback t) : Profile A.set where
  card := A.card
  count := A.count
  small := A.small
  degree := by
    refine ⟨A.pt 18, ?_⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    simp only [A.inj.eq_iff]
    exact (degree_lower i).trans (Nat.add_le_add_right (A.degree i) _)
  exterior := A.exterior ht h

end Orchard.Nineteen.Model

#print axioms Orchard.Nineteen.Model.exterior
#print axioms Orchard.Nineteen.Model.profile
