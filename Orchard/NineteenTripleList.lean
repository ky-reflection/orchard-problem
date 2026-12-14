import Orchard.NineteenEdges

/-!
# The 52 triple lines of the exceptional orchard

The list uses two labels per line. Distinctness and exact multiplicity
are checked from the incidence predicate. The line count already proved
for the configuration then guarantees that the list is exhaustive.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

def base (i : Fin 52) : Fin 19 × Fin 19 :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8),
   (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,16),
   (2,3), (2,4), (2,5), (2,6), (2,7), (2,17), (3,4), (3,5),
   (3,6), (3,7), (3,16), (4,5), (4,6), (4,7), (4,15), (5,6),
   (5,8), (5,14), (5,15), (6,13), (6,14), (7,12), (7,13), (7,14),
   (8,11), (8,12), (8,13), (9,10), (9,11), (9,12), (9,13),
   (10,11), (10,12), (10,13), (11,12), (11,14)].get i

def baseMark (b : Fin 52) (i : Fin 19) : Bool :=
  marked (base b).1 (base b).2 i

theorem base_checked : ∀ b, (base b).1 ≠ (base b).2 ∧
    (univ.filter fun k => baseMark b k = true).card = 3 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem base_separate : ∀ a b : Fin 52,
    baseMark b (base a).1 = true → baseMark b (base a).2 = true → a = b := by
  decide +kernel

def tripleDegree (i : Fin 19) : ℕ :=
  if i.val = 18 then 6 else if i.val % 2 = 1 ∧ i.val % 3 ≠ 0 then 9 else 8

theorem degree_checked : ∀ i : Fin 19,
    (univ.filter fun b => baseMark b i = true).card = tripleDegree i := by
  decide +kernel

def baseLine (t : ℝ) (b : Fin 52) : Set Point :=
  line (point t (base b).1) (point t (base b).2)

variable {t : ℝ} (ht : cubic t = 0)
include ht

theorem mem_baseLine (b : Fin 52) (i : Fin 19) :
    point t i ∈ baseLine t b ↔ baseMark b i = true := collinear_iff ht _ _ _

theorem baseLine_injective : Function.Injective (baseLine t) := by
  intro a b hab
  have h₁ : point t (base a).1 ∈ baseLine t a := left_mem_line _ _
  have h₂ : point t (base a).2 ∈ baseLine t a := right_mem_line _ _
  rw [hab, mem_baseLine ht] at h₁ h₂
  exact base_separate a b h₁ h₂

theorem baseLine_eq : tripleLines (configuration t) = univ.image (baseLine t) := by
  symm
  apply eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨b, _, rfl⟩ := mem_image.mp hl
    apply mem_tripleLines.mpr
    refine ⟨⟨_, _, (injective ht).ne (base_checked b).1, rfl⟩, ?_⟩
    rw [baseLine, card_on_pair ht]
    exact (base_checked b).2
  · rw [card_image_of_injective _ (baseLine_injective ht)]
    change triples (configuration t) ≤ _
    rw [triples_configuration ht]
    decide

theorem card_incident_triple (i : Fin 19) :
    (incidentLines (configuration t) (point t i) 3).card = tripleDegree i := by
  change ((tripleLines (configuration t)).filter fun l => point t i ∈ l).card = _
  rw [baseLine_eq ht, filter_image, card_image_of_injective _ (baseLine_injective ht)]
  have h :
      (univ.filter fun b => point t i ∈ baseLine t b) =
      (univ.filter fun b => baseMark b i = true) := by
    ext b
    simp only [mem_filter, mem_baseLine ht]
  rw [h, degree_checked]

end Orchard.Nineteen

#print axioms Orchard.Nineteen.baseLine_eq
#print axioms Orchard.Nineteen.card_incident_triple
