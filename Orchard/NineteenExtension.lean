import Orchard.NineteenChart
import Orchard.NineteenEdges

/-!
# Extending the exceptional 19-point configuration

A point outside the original configuration lies on at most three
ordinary lines. The finite check uses the dual determinants of the
fifteen ordinary lines. It omits pairs through the original centre,
which cannot meet again at an exterior point.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

/-- Coefficients of the affine equation through the two labelled ends. -/
def equation (e : Fin 15) : Seed :=
  let p := coords (edge e).1
  let q := coords (edge e).2
  ⟨p.2.sub q.2, q.1.sub p.1, (p.1.mul q.2).sub (q.1.mul p.2)⟩

def volume (p q r : Seed) : Coeff :=
  let a := p.x.mul ((q.y.mul r.z).sub (q.z.mul r.y))
  let b := p.y.mul ((q.x.mul r.z).sub (q.z.mul r.x))
  let c := p.z.mul ((q.x.mul r.y).sub (q.y.mul r.x))
  a.sub (b.sub c)

def possible (e f : Fin 15) : Finset (Fin 15) :=
  univ.filter fun g => (volume (equation e) (equation f) (equation g)).norm = 0

set_option maxHeartbeats 5000000 in
theorem possible_checked : ∀ e f : Fin 15, e ≠ f →
    ¬ ((edge e).2 = 18 ∧ (edge f).2 = 18) → (possible e f).card ≤ 3 := by
  decide +kernel

private theorem common_det (p : Point) (a b c : Homogeneous)
    (ha : a.x*p.1 + a.y*p.2 + a.z = 0)
    (hb : b.x*p.1 + b.y*p.2 + b.z = 0)
    (hc : c.x*p.1 + c.y*p.2 + c.z = 0) : Homogeneous.det a b c = 0 := by
  unfold Homogeneous.det
  linear_combination (b.x*c.y - b.y*c.x)*ha +
    (c.x*a.y - c.y*a.x)*hb + (a.x*b.y - a.y*b.x)*hc

variable {t : ℝ} (ht : cubic t = 0)

include ht

theorem equation_iff (p : Point) (e : Fin 15) :
    p ∈ chord t e ↔
      ((equation e).eval t).x*p.1 + ((equation e).eval t).y*p.2 + ((equation e).eval t).z = 0 := by
  rw [chord, mem_line, Collinear, ← sub_eq_zero]
  apply Iff.of_eq
  congr 1
  simp only [point, equation, Seed.eval, Coeff.eval_mul ht, Coeff.eval_sub]
  ring

theorem volume_eval (a b c : Seed) :
    (volume a b c).eval t = Homogeneous.det (a.eval t) (b.eval t) (c.eval t) := by
  simp only [volume, Seed.eval, Homogeneous.det, Coeff.eval_mul ht, Coeff.eval_sub]
  ring

theorem incidentEdges_subset {p : Point} {e f : Fin 15}
    (he : p ∈ chord t e) (hf : p ∈ chord t f) : incidentEdges t p ⊆ possible e f := by
  intro g hg
  have hg' : p ∈ chord t g := (mem_filter.mp hg).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hn
  apply Coeff.eval_ne_zero ht hn
  rw [volume_eval ht]
  exact common_det p _ _ _ ((equation_iff ht p e).mp he) ((equation_iff ht p f).mp hf)
    ((equation_iff ht p g).mp hg')

theorem incident_ordinary_le_three {p : Point} (hp : p ∉ configuration t) :
    (incidentLines (configuration t) p 2).card ≤ 3 := by
  rw [card_incident_ordinary ht]
  by_cases h : 1 < (incidentEdges t p).card
  · obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp h
    have hpe : p ∈ chord t e := (mem_filter.mp he).2
    have hpf : p ∈ chord t f := (mem_filter.mp hf).2
    have hpc : p ≠ point t 18 := by
      intro heq
      exact hp (heq.symm ▸ mem_image_of_mem (point t) (mem_univ (18 : Fin 19)))
    have centre (g : Fin 15) (hg : p ∈ chord t g) (hc : (edge g).2 = 18) :
        chord t g = line p (point t 18) :=
      line_unique (mem_ordinaryLines.mp (ordinary_chord ht g)).1 hg
        ((mem_chord_iff ht g 18).mpr (Or.inr hc.symm)) hpc
    apply le_trans (card_le_card (incidentEdges_subset ht hpe hpf))
    apply possible_checked e f hef
    rintro ⟨hec, hfc⟩
    exact hef (chord_injective ht ((centre e hpe hec).trans (centre f hpf hfc).symm))
  · omega

/-- An unconditional upper bound for adding one point to this realization. -/
theorem insert_le_55 {p : Point} (hp : p ∉ configuration t) :
    triples (insert p (configuration t)) ≤ 55 := by
  have hg := triples_insert hp
  rw [triples_configuration ht] at hg
  have hu := incident_ordinary_le_three ht hp
  omega

end Orchard.Nineteen

#print axioms Orchard.Nineteen.possible_checked
#print axioms Orchard.Nineteen.incident_ordinary_le_three
#print axioms Orchard.Nineteen.insert_le_55
