import Orchard.Degrees
import Orchard.NineteenRetention

/-!
# Arbitrary real realizations of the exceptional incidence list

The five-triangle bound uses only the ordinary edges. The sharper
profile additionally requires a homogeneous representative for each
exterior point, compatible with all the lines spanned by the seed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen

/-- Index of the triangle of ordinary edges containing a given edge. -/
def triangle (e : Fin 15) : Fin 5 :=
  match e.val with
  | 0 | 1 | 11 => 0
  | 4 | 5 | 13 => 1
  | 8 | 9 | 14 => 2
  | 2 | 3 | 10 => 3
  | _ => 4

theorem triangle_separation : ∀ e f, Apart e f → triangle e ≠ triangle f := by
  decide +kernel

/-- A realization of the incidence table, with arbitrary real coordinates. -/
structure Model where
  pt : Fin 19 → Point
  incidence : ∀ i j k, Collinear (pt i) (pt j) (pt k) ↔ marked i j k = true

namespace Model

variable (A : Model)

def set : Finset Point := univ.image A.pt

def side (e : Fin 15) : Set Point := line (A.pt (edge e).1) (A.pt (edge e).2)

def meeting (p : Point) : Finset (Fin 15) := univ.filter fun e => p ∈ A.side e

theorem inj : Function.Injective A.pt := by
  intro i j hi
  by_contra hij
  obtain ⟨k, hk⟩ := separated i j hij
  have hc : Collinear (A.pt i) (A.pt j) (A.pt k) := by rw [hi]; simp [Collinear]
  have hm := (A.incidence i j k).mp hc
  simp [hk] at hm

theorem card : A.set.card = 19 := by
  rw [set, card_image_of_injective _ A.inj]
  decide

theorem count : triples A.set = 52 := by
  have hc := six_mul_triples_image A.pt A.inj marked A.incidence
  rw [counted] at hc
  unfold set
  omega

theorem pair_card (i j : Fin 19) : (pointsOn A.set (line (A.pt i) (A.pt j))).card =
    (univ.filter fun k => marked i j k = true).card := by
  rw [set, pointsOn_image, card_image_of_injective _ A.inj]
  congr 1
  ext k
  simp only [onLine, mem_filter, A.incidence]

theorem pair_of_line {l : Set Point} (hl : l ∈ lines A.set) :
    ∃ i j, i ≠ j ∧ l = line (A.pt i) (A.pt j) := by
  obtain ⟨⟨p, q⟩, h, rfl⟩ := mem_image.mp hl
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp h
  change p ∈ univ.image A.pt at hp
  change q ∈ univ.image A.pt at hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  exact ⟨i, j, fun h => hne (congrArg A.pt h), rfl⟩

theorem small : highLines A.set = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨i, j, h, rfl⟩ := A.pair_of_line (mem_filter.mp hl).1
  have hc := (mem_highLines.mp hl).2
  rw [A.pair_card] at hc
  exact (by decide : ¬ 4 ≤ 3) (hc.trans (at_most_three i j h))

theorem side_line (e : Fin 15) : IsLine (A.side e) :=
  ⟨_, _, A.inj.ne (edge_checked e).1, rfl⟩

theorem mem_side (e : Fin 15) (i : Fin 19) :
    A.pt i ∈ A.side e ↔ i = (edge e).1 ∨ i = (edge e).2 :=
  (A.incidence _ _ _).trans ((edge_checked e).2 i)

theorem side_inj : Function.Injective A.side := by
  intro e f he
  have h₁ : A.pt (edge e).1 ∈ A.side e := left_mem_line _ _
  have h₂ : A.pt (edge e).2 ∈ A.side e := right_mem_line _ _
  rw [he, A.mem_side] at h₁ h₂
  exact edge_separate e f h₁ h₂

theorem ordinary_le (p : Point) : (incidentLines A.set p 2).card ≤ (A.meeting p).card := by
  apply le_trans _ (card_image_le (f := A.side) (s := A.meeting p))
  apply card_le_card
  intro l hl
  obtain ⟨hl', hp⟩ := mem_filter.mp hl
  obtain ⟨i, j, hn, rfl⟩ := A.pair_of_line (mem_filter.mp hl').1
  have hc := (mem_ordinaryLines.mp hl').2
  rw [A.pair_card] at hc
  obtain ⟨e, he⟩ := edge_cover i j hn hc
  have h : A.side e = line (A.pt i) (A.pt j) := by
    apply line_unique (A.side_line e) _ _ (A.inj.ne hn)
    · rw [A.mem_side]; rcases he with he | he <;> simp [he]
    · rw [A.mem_side]; rcases he with he | he <;> simp [he]
  exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, h.symm ▸ hp⟩, h⟩

theorem apart {p : Point} (hp : p ∉ A.set) {e f : Fin 15} (hne : e ≠ f)
    (he : e ∈ A.meeting p) (hf : f ∈ A.meeting p) : Apart e f := by
  have separate (i : Fin 19) (hi : A.pt i ∈ A.side e) (hj : A.pt i ∈ A.side f) : False := by
    have hpi : p ≠ A.pt i := by
      intro h
      exact hp (h.symm ▸ mem_image_of_mem A.pt (mem_univ i))
    have h₁ := line_unique (A.side_line e) (mem_filter.mp he).2 hi hpi
    have h₂ := line_unique (A.side_line f) (mem_filter.mp hf).2 hj hpi
    exact hne (A.side_inj (h₁.trans h₂.symm))
  exact ⟨fun h => separate _ (left_mem_line _ _) ((A.mem_side f _).mpr (Or.inl h)),
    fun h => separate _ (left_mem_line _ _) ((A.mem_side f _).mpr (Or.inr h)),
    fun h => separate _ (right_mem_line _ _) ((A.mem_side f _).mpr (Or.inl h)),
    fun h => separate _ (right_mem_line _ _) ((A.mem_side f _).mpr (Or.inr h))⟩

/-- This bound does not require projective equivalence to the coordinates. -/
theorem insert_le_57 {p : Point} (hp : p ∉ A.set) : triples (insert p A.set) ≤ 57 := by
  have h : Set.InjOn triangle ↑(A.meeting p) := by
    intro e he f hf ht
    by_contra hne
    exact triangle_separation e f (A.apart hp hne he hf) ht
  have hm : (A.meeting p).card ≤ 5 := by
    rw [← card_image_of_injOn h]
    exact le_trans (card_le_univ _) (by decide)
  have hu := A.ordinary_le p
  have hc := triples_insert hp
  rw [A.count] at hc
  omega

theorem degree (i : Fin 19) : tripleDegree i ≤ (incidentLines A.set (A.pt i) 3).card := by
  obtain ⟨t, ht⟩ := exists_root
  have he : A.meeting (A.pt i) = incidentEdges t (point t i) := by
    ext e
    simp only [meeting, incidentEdges, mem_filter, A.mem_side, mem_chord_iff ht]
  have h₁ := A.ordinary_le (A.pt i)
  rw [he, ← card_incident_ordinary ht] at h₁
  have h₂ := incident_partition_no_high
    (show A.pt i ∈ A.set from mem_image_of_mem _ (mem_univ _)) A.small
  rw [A.card] at h₂
  have h₃ := incident_partition_no_high
    (show point t i ∈ configuration t from mem_image_of_mem _ (mem_univ _)) (no_high_lines ht)
  rw [card_configuration ht, card_incident_triple ht] at h₃
  omega

theorem base_of_triple {l : Set Point} (hl : l ∈ tripleLines A.set) :
    ∃ b, l = line (A.pt (base b).1) (A.pt (base b).2) := by
  obtain ⟨t, ht⟩ := exists_root
  obtain ⟨i, j, hn, rfl⟩ := A.pair_of_line (mem_filter.mp hl).1
  have hc := (mem_tripleLines.mp hl).2
  rw [A.pair_card] at hc
  have hx : line (point t i) (point t j) ∈ tripleLines (configuration t) := by
    apply mem_tripleLines.mpr
    exact ⟨⟨_, _, (injective ht).ne hn, rfl⟩, (card_on_pair ht i j).trans hc⟩
  rw [baseLine_eq ht] at hx
  obtain ⟨b, _, hb⟩ := mem_image.mp hx
  refine ⟨b, line_unique (mem_tripleLines.mp hl).1 ?_ ?_ (A.inj.ne (base_checked b).1)⟩
  · rw [mem_line, A.incidence, ← collinear_iff ht, ← mem_line, ← hb]
    exact left_mem_line _ _
  · rw [mem_line, A.incidence, ← collinear_iff ht, ← mem_line, ← hb]
    exact right_mem_line _ _

end Model
end Orchard.Nineteen

#print axioms Orchard.Nineteen.Model.insert_le_57
#print axioms Orchard.Nineteen.Model.degree
#print axioms Orchard.Nineteen.Model.base_of_triple
