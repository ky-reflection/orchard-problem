import Orchard.NineteenExtension

/-!
# An exact one-point extension

In the chosen affine chart the point `(-84, 84)` lies on precisely three
of the ordinary lines and avoids every triple line of the old orchard.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

def extra : Point := (-84, 84)

def hits (i j : Fin 19) : Bool :=
  i == j || (i == 0 && j == 9) || (i == 9 && j == 0) ||
    (i == 3 && j == 12) || (i == 12 && j == 3) ||
    (i == 15 && j == 18) || (i == 18 && j == 15)

def extraArea (i j : Fin 19) : Coeff :=
  let p := coords i
  let q := coords j
  ((q.1.sub p.1).mul (Coeff.sub ⟨84,0,0⟩ p.2)).sub
    ((q.2.sub p.2).mul (Coeff.sub ⟨-84,0,0⟩ p.1))

set_option maxHeartbeats 1000000 in
theorem extra_checked : ∀ i j : Fin 19,
    if hits i j then extraArea i j = Coeff.zero else (extraArea i j).norm ≠ 0 := by
  decide +kernel

theorem extra_separated : ∀ i : Fin 19, ∃ j, hits i j = false := by
  decide +kernel

theorem hits_ordinary : ∀ i j : Fin 19, i ≠ j → hits i j = true →
    (univ.filter fun k => marked i j k = true).card = 2 := by
  decide +kernel

variable {t : ℝ} (ht : cubic t = 0)
include ht

theorem extra_mem_iff (i j : Fin 19) :
    extra ∈ line (point t i) (point t j) ↔ hits i j = true := by
  have h : extra ∈ line (point t i) (point t j) ↔ (extraArea i j).eval t = 0 := by
    have h₁ : Coeff.eval ⟨-84,0,0⟩ t = -84 := by norm_num [Coeff.eval]
    have h₂ : Coeff.eval ⟨84,0,0⟩ t = 84 := by norm_num [Coeff.eval]
    simp only [mem_line, Collinear, point, extra, extraArea, Coeff.eval_sub,
      Coeff.eval_mul ht, h₁, h₂, sub_eq_zero]
  rw [h]
  have cert := extra_checked i j
  split at cert
  · rename_i he
    simp [cert, he, Coeff.eval, Coeff.zero]
  · rename_i he
    exact iff_of_false (Coeff.eval_ne_zero ht cert) he

theorem extra_outside : extra ∉ configuration t := by
  intro hp
  obtain ⟨i, _, hi⟩ := mem_image.mp hp
  obtain ⟨j, hj⟩ := extra_separated i
  have h := (extra_mem_iff ht i j).mp (hi ▸ left_mem_line (point t i) (point t j))
  simp [hj] at h

theorem extra_ordinary : (incidentLines (configuration t) extra 2).card = 3 := by
  rw [card_incident_ordinary ht]
  have he : incidentEdges t extra =
      univ.filter fun e => hits (edge e).1 (edge e).2 = true := by
    ext e
    simp only [incidentEdges, mem_filter, chord, extra_mem_iff ht]
  rw [he]
  decide +kernel

theorem extra_triples : incidentLines (configuration t) extra 3 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  have hline : l ∈ lines (configuration t) := (mem_filter.mp (mem_filter.mp hl).1).1
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hline
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  change p ∈ univ.image (point t) at hp
  change q ∈ univ.image (point t) at hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  have hij : i ≠ j := fun he => hne (congrArg (point t) he)
  obtain ⟨⟨_, hc⟩, he⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
  change (pointsOn (configuration t) (line (point t i) (point t j))).card = 3 at hc
  rw [card_on_pair ht, hits_ordinary i j hij ((extra_mem_iff ht i j).mp he)] at hc
  omega

theorem insert_extra : triples (insert extra (configuration t)) = 55 := by
  have h := triples_insert (extra_outside ht)
  rw [extra_triples ht, card_empty, triples_configuration ht, extra_ordinary ht] at h
  omega

/-- The maximum over one-point extensions of this fixed realization. -/
theorem best_extension :
    IsGreatest {v : ℕ | ∃ p : Point, p ∉ configuration t ∧
        triples (insert p (configuration t)) = v} 55 := by
  refine ⟨⟨extra, extra_outside ht, insert_extra ht⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact insert_le_55 ht hp

end Orchard.Nineteen

#print axioms Orchard.Nineteen.extra_outside
#print axioms Orchard.Nineteen.insert_extra
#print axioms Orchard.Nineteen.best_extension
