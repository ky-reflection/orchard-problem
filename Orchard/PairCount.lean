import Orchard.Lines
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Ordered pairs on a family of lines

The fibres of the line map partition ordered distinct pairs. Restricting
to lines with exactly three points gives a factor of six, including when
other lines contain more than three points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

def linePairs (S : Finset Point) (L : Finset (Set Point)) : Finset (Point × Point) :=
  S.offDiag.filter fun x => line x.1 x.2 ∈ L

theorem mem_linePairs {S : Finset Point} {L : Finset (Set Point)} {x : Point × Point} :
    x ∈ linePairs S L ↔ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ line x.1 x.2 ∈ L := by
  simp only [linePairs, mem_filter, mem_offDiag, and_assoc]

theorem line_pair_fiber (S : Finset Point) {L : Finset (Set Point)}
    {l : Set Point} (hl : IsLine l) (h : l ∈ L) :
    ((linePairs S L).filter fun x => line x.1 x.2 = l) = (pointsOn S l).offDiag := by
  ext ⟨p, q⟩
  simp only [mem_filter, mem_linePairs, mem_offDiag, mem_pointsOn]
  constructor
  · rintro ⟨⟨hp, hq, hne, _⟩, rfl⟩
    exact ⟨⟨hp, left_mem_line _ _⟩, ⟨hq, right_mem_line _ _⟩, hne⟩
  · rintro ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩, hne⟩
    have he := line_unique hl hp' hq' hne
    exact ⟨⟨hp, hq, hne, he ▸ h⟩, he.symm⟩

theorem card_linePairs (S : Finset Point) {L : Finset (Set Point)}
    (hL : ∀ l ∈ L, IsLine l) :
    (linePairs S L).card = ∑ l ∈ L, (pointsOn S l).card * ((pointsOn S l).card - 1) := by
  have hm : (↑(linePairs S L) : Set (Point × Point)).MapsTo
      (fun x => line x.1 x.2) ↑L := fun _ h => (mem_linePairs.mp h).2.2.2
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro l hl
  rw [line_pair_fiber S (hL l hl) hl, offDiag_card, Nat.mul_sub_one]

theorem pair_partition (S : Finset Point) :
    S.card * (S.card - 1) =
      ∑ l ∈ lines S, (pointsOn S l).card * ((pointsOn S l).card - 1) := by
  have he : linePairs S (lines S) = S.offDiag := by
    apply filter_true_of_mem
    exact fun x hx => mem_image_of_mem (fun p : Point × Point => line p.1 p.2) hx
  rw [← card_linePairs S (fun _ h => (mem_lines.mp h).1), he, offDiag_card, Nat.mul_sub_one]

theorem six_mul_triples (S : Finset Point) :
    6 * triples S = (linePairs S (tripleLines S)).card := by
  rw [card_linePairs S (fun _ h => (mem_tripleLines.mp h).1)]
  calc
    _ = ∑ _ ∈ tripleLines S, (6 : ℕ) := by simp [triples, Nat.mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      rw [(mem_tripleLines.mp hl).2]

section Indexed
variable {ι : Type} [Fintype ι] (f : ι → Point)

/-- The indices which lie on a particular line, in a finite labelled model. -/
def onLine (i j : ι) := univ.filter fun k => Collinear (f i) (f j) (f k)

theorem pointsOn_image (i j : ι) :
    pointsOn (univ.image f) (line (f i) (f j)) = (onLine f i j).image f := by
  ext p
  rw [mem_pointsOn, mem_image]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, h⟩
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    exact ⟨⟨k, mem_univ _, rfl⟩, (mem_filter.mp hk).2⟩

theorem six_mul_triples_index (hf : Function.Injective f) :
    6 * triples (univ.image f) =
      (univ.offDiag.filter fun x : ι × ι => (onLine f x.1 x.2).card = 3).card := by
  have hi (i j : ι) : (pointsOn (univ.image f) (line (f i) (f j))).card =
      (onLine f i j).card := by rw [pointsOn_image, card_image_of_injective _ hf]
  rw [six_mul_triples]
  symm
  apply card_bij (fun x _ => (f x.1, f x.2))
  · rintro ⟨i, j⟩ h
    obtain ⟨hne, hc⟩ := mem_filter.mp h
    have e : f i ≠ f j := hf.ne (mem_offDiag.mp hne).2.2
    exact mem_linePairs.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      e, mem_tripleLines.mpr ⟨⟨_, _, e, rfl⟩, (hi i j).trans hc⟩⟩
  · intro x _ y _ he
    exact Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))
  · rintro ⟨p, q⟩ h
    obtain ⟨hp, hq, hne, hl⟩ := mem_linePairs.mp h
    change p ∈ univ.image f at hp
    change q ∈ univ.image f at hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    refine ⟨(i, j), mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩, rfl⟩
    · exact fun hij => hne (congrArg f hij)
    · exact (hi i j).symm.trans (mem_tripleLines.mp hl).2

/-- A finite incidence test can be checked using booleans without deciding
    equality of real numbers or constructing a set of lines computationally. -/
theorem six_mul_triples_image (hf : Function.Injective f) (b : ι → ι → ι → Bool)
    (hb : ∀ i j k, Collinear (f i) (f j) (f k) ↔ b i j k = true) :
    6 * triples (univ.image f) =
      (univ.offDiag.filter fun x : ι × ι =>
        (univ.filter fun k => b x.1 x.2 k = true).card = 3).card := by
  have h (i j : ι) : onLine f i j = univ.filter fun k => b i j k = true := by
    ext k
    simp only [onLine, mem_filter, hb]
  rw [six_mul_triples_index f hf]
  simp only [h]

end Indexed
end Orchard

#print axioms Orchard.pair_partition
#print axioms Orchard.six_mul_triples
#print axioms Orchard.six_mul_triples_index
#print axioms Orchard.six_mul_triples_image
