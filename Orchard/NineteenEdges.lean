import Orchard.EditPoints
import Orchard.NineteenResult

/-!
# The fifteen ordinary lines in the exceptional orchard

Each ordinary line is identified by one unordered pair of labels. The
reverse inclusion below starts with an arbitrary actual ordinary line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

def edge (e : Fin 15) : Fin 19 × Fin 19 :=
  match e.val with
  | 0  => (0, 9)
  | 1  => (0, 18)
  | 2  => (2, 8)
  | 3  => (2, 14)
  | 4  => (3, 12)
  | 5  => (3, 18)
  | 6  => (4, 10)
  | 7  => (4, 16)
  | 8  => (6, 15)
  | 9  => (6, 18)
  | 10 => (8, 14)
  | 11 => (9, 18)
  | 12 => (10, 16)
  | 13 => (12, 18)
  | _  => (15, 18)

theorem edge_checked : ∀ e : Fin 15, (edge e).1 ≠ (edge e).2 ∧
    ∀ k, marked (edge e).1 (edge e).2 k = true ↔
      k = (edge e).1 ∨ k = (edge e).2 := by
  decide +kernel

theorem edge_separate : ∀ e f : Fin 15,
    ((edge e).1 = (edge f).1 ∨ (edge e).1 = (edge f).2) →
    ((edge e).2 = (edge f).1 ∨ (edge e).2 = (edge f).2) → e = f := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem edge_cover : ∀ i j : Fin 19, i ≠ j →
    (univ.filter fun k => marked i j k = true).card = 2 →
    ∃ e, edge e = (i,j) ∨ edge e = (j,i) := by
  decide +kernel

def chord (t : ℝ) (e : Fin 15) : Set Point :=
  line (point t (edge e).1) (point t (edge e).2)

def incidentEdges (t : ℝ) (p : Point) : Finset (Fin 15) :=
  univ.filter fun e => p ∈ chord t e

variable {t : ℝ} (ht : cubic t = 0)

include ht

theorem card_on_pair (i j : Fin 19) :
    (pointsOn (configuration t) (line (point t i) (point t j))).card =
      (univ.filter fun k => marked i j k = true).card := by
  rw [configuration, pointsOn_image, card_image_of_injective _ (injective ht)]
  congr 1
  ext k
  simp only [onLine, mem_filter, collinear_iff ht]

theorem mem_chord_iff (e : Fin 15) (k : Fin 19) :
    point t k ∈ chord t e ↔ k = (edge e).1 ∨ k = (edge e).2 :=
  (collinear_iff ht _ _ _).trans ((edge_checked e).2 k)

theorem chord_injective : Function.Injective (chord t) := by
  intro e f he
  have first : point t (edge e).1 ∈ chord t e := left_mem_line _ _
  have second : point t (edge e).2 ∈ chord t e := right_mem_line _ _
  rw [he, mem_chord_iff ht] at first second
  exact edge_separate e f first second

theorem ordinary_chord (e : Fin 15) : chord t e ∈ ordinaryLines (configuration t) := by
  have h := (edge_checked e).1
  apply mem_ordinaryLines.mpr
  refine ⟨⟨_, _, (injective ht).ne h, rfl⟩, ?_⟩
  rw [chord, card_on_pair ht]
  have hset : (univ.filter fun k => marked (edge e).1 (edge e).2 k = true) =
      {(edge e).1, (edge e).2} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, (edge_checked e).2, mem_insert, mem_singleton]
  rw [hset]
  simp [h]

theorem ordinary_eq : ordinaryLines (configuration t) = univ.image (chord t) := by
  ext l
  constructor
  · intro hl
    have hline : l ∈ lines (configuration t) := (mem_filter.mp hl).1
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hline
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
    change p ∈ univ.image (point t) at hp
    change q ∈ univ.image (point t) at hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    have hij : i ≠ j := fun he => hne (congrArg (point t) he)
    have hc := (mem_ordinaryLines.mp hl).2
    change (pointsOn (configuration t) (line (point t i) (point t j))).card = 2 at hc
    rw [card_on_pair ht] at hc
    obtain ⟨e, he⟩ := edge_cover i j hij hc
    apply mem_image.mpr
    refine ⟨e, mem_univ _, ?_⟩
    rcases he with he | he
    · rw [chord, he]
    · rw [chord, he]
      exact line_unique ⟨_, _, (injective ht).ne hij.symm, rfl⟩
        (right_mem_line _ _) (left_mem_line _ _) ((injective ht).ne hij)
  · intro hl
    obtain ⟨e, _, rfl⟩ := mem_image.mp hl
    exact ordinary_chord ht e

theorem card_ordinary : (ordinaryLines (configuration t)).card = 15 := by
  rw [ordinary_eq ht, card_image_of_injective _ (chord_injective ht)]
  decide

theorem card_incident_ordinary (p : Point) :
    (incidentLines (configuration t) p 2).card = (incidentEdges t p).card := by
  change ((ordinaryLines (configuration t)).filter fun l => p ∈ l).card = _
  rw [ordinary_eq ht, filter_image, card_image_of_injective _ (chord_injective ht)]
  rfl

end Orchard.Nineteen

#print axioms Orchard.Nineteen.ordinary_eq
#print axioms Orchard.Nineteen.card_incident_ordinary
