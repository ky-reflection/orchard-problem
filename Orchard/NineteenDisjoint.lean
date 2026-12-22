import Orchard.NineteenExtension
import Orchard.NineteenTripleList

/-!
# Exterior crossings of two ordinary lines

If two distinct ordinary lines meet outside the orchard, their
endpoints are disjoint. The dual determinant computation rules out
all 52 triple lines through such a crossing, also at infinity.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

def baseEquation (b : Fin 52) : Seed :=
  let p := coords (base b).1
  let q := coords (base b).2
  ⟨p.2.sub q.2, q.1.sub p.1, (p.1.mul q.2).sub (q.1.mul p.2)⟩

def Apart (e f : Fin 15) : Prop :=
  (edge e).1 ≠ (edge f).1 ∧ (edge e).1 ≠ (edge f).2 ∧
  (edge e).2 ≠ (edge f).1 ∧ (edge e).2 ≠ (edge f).2

instance (e f : Fin 15) : Decidable (Apart e f) := by
  unfold Apart
  infer_instance

set_option maxHeartbeats 15000000 in
theorem mixed_checked : ∀ e f : Fin 15, e < f → Apart e f →
    ∀ b : Fin 52, (volume (equation e) (equation f) (baseEquation b)).norm ≠ 0 := by
  decide +kernel

def vanishes (x a : Homogeneous) : Prop := a.x*x.x + a.y*x.y + a.z*x.z = 0

theorem common_vanishing {x a b c : Homogeneous} (hx : x.Valid)
    (ha : vanishes x a) (hb : vanishes x b) (hc : vanishes x c) :
    Homogeneous.det a b c = 0 := by
  unfold vanishes at ha hb hc
  unfold Homogeneous.det
  rcases hx with hx | hy | hz
  · refine ((mul_eq_zero (b := x.x)).mp ?_).resolve_right hx
    linear_combination (b.y*c.z - b.z*c.y)*ha +
      (c.y*a.z - c.z*a.y)*hb + (a.y*b.z - a.z*b.y)*hc
  · refine ((mul_eq_zero (b := x.y)).mp ?_).resolve_right hy
    linear_combination (b.z*c.x - b.x*c.z)*ha +
      (c.z*a.x - c.x*a.z)*hb + (a.z*b.x - a.x*b.z)*hc
  · refine ((mul_eq_zero (b := x.z)).mp ?_).resolve_right hz
    linear_combination (b.x*c.y - b.y*c.x)*ha +
      (c.x*a.y - c.y*a.x)*hb + (a.x*b.y - a.y*b.x)*hc

variable {t : ℝ} (ht : cubic t = 0)
include ht

theorem mixed_impossible {x : Homogeneous} (hx : x.Valid) {e f : Fin 15}
    (h : e < f) (hd : Apart e f)
    (he : vanishes x ((equation e).eval t))
    (hf : vanishes x ((equation f).eval t))
    (b : Fin 52) : ¬ vanishes x ((baseEquation b).eval t) := by
  intro hb
  apply Coeff.eval_ne_zero ht (mixed_checked e f h hd b)
  rw [volume_eval ht]
  exact common_vanishing hx he hf hb

theorem baseEquation_iff (p : Point) (b : Fin 52) :
    p ∈ baseLine t b ↔ vanishes (Homogeneous.lift p) ((baseEquation b).eval t) := by
  rw [baseLine, mem_line, Collinear, ← sub_eq_zero]
  apply Iff.of_eq
  congr 1
  simp only [point, baseEquation, Seed.eval, Coeff.eval_mul ht, Coeff.eval_sub,
    Homogeneous.lift]
  ring

theorem exterior_apart {p : Point} (hp : p ∉ configuration t) {e f : Fin 15}
    (hne : e ≠ f) (he : p ∈ chord t e) (hf : p ∈ chord t f) : Apart e f := by
  have separate (i : Fin 19) (hi : point t i ∈ chord t e) (hj : point t i ∈ chord t f) :
      False := by
    have hpi : p ≠ point t i := by
      intro h
      exact hp (h.symm ▸ mem_image_of_mem (point t) (mem_univ i))
    have h₁ := line_unique (mem_ordinaryLines.mp (ordinary_chord ht e)).1 he hi hpi
    have h₂ := line_unique (mem_ordinaryLines.mp (ordinary_chord ht f)).1 hf hj hpi
    exact hne (chord_injective ht (h₁.trans h₂.symm))
  exact ⟨fun h => separate _ (left_mem_line _ _) ((mem_chord_iff ht f _).mpr (Or.inl h)),
    fun h => separate _ (left_mem_line _ _) ((mem_chord_iff ht f _).mpr (Or.inr h)),
    fun h => separate _ (right_mem_line _ _) ((mem_chord_iff ht f _).mpr (Or.inl h)),
    fun h => separate _ (right_mem_line _ _) ((mem_chord_iff ht f _).mpr (Or.inr h))⟩

theorem incident_triple_eq_empty {p : Point} (hp : p ∉ configuration t)
    (h : 2 ≤ (incidentLines (configuration t) p 2).card) :
    incidentLines (configuration t) p 3 = ∅ := by
  rw [card_incident_ordinary ht] at h
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp h
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨hl', hpl⟩ := mem_filter.mp hl
  change l ∈ tripleLines (configuration t) at hl'
  rw [baseLine_eq ht] at hl'
  obtain ⟨b, _, rfl⟩ := mem_image.mp hl'
  have hv : (Homogeneous.lift p).Valid := Or.inr (Or.inr one_ne_zero)
  have incident (g : Fin 15) (hg : g ∈ incidentEdges t p) :
      vanishes (Homogeneous.lift p) ((equation g).eval t) := by
    simp only [vanishes, Homogeneous.lift, mul_one]
    exact (equation_iff ht p g).mp (mem_filter.mp hg).2
  have hb := (baseEquation_iff ht p b).mp hpl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mixed_impossible ht hv hlt
      (exterior_apart ht hp hne (mem_filter.mp he).2 (mem_filter.mp hf).2)
      (incident e he) (incident f hf) b hb
  · exact mixed_impossible ht hv hgt
      (exterior_apart ht hp hne.symm (mem_filter.mp hf).2 (mem_filter.mp he).2)
      (incident f hf) (incident e he) b hb

end Orchard.Nineteen

#print axioms Orchard.Nineteen.mixed_checked
#print axioms Orchard.Nineteen.incident_triple_eq_empty
