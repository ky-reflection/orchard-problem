import Orchard.CubicLine
import Orchard.RealRows
import triples.orchard_tail_bridge

/-!
# Smooth and singular original points

Incidence rows count the smooth zeros. In the cubic part of the tail
argument the interior contains every original zero, including a possible
singular one. This file records the two complements separately.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form)
open OrchardLosses (Small)

variable {S : Finset Point} {d : ℕ} {F : Form ℝ} {p : Point} {l : Set Point}

def singularSet (S : Finset Point) (F : Form ℝ) :=
  (zeroSet S F).filter fun p => ¬ F.smooth p

def offSet (S : Finset Point) (F : Form ℝ) :=
  S.filter fun p => F.value p.1 p.2 ≠ 0

@[simp] theorem mem_singularSet :
    p ∈ singularSet S F ↔ p ∈ S ∧ F.value p.1 p.2 = 0 ∧ ¬ F.smooth p := by
  simp only [singularSet, Finset.mem_filter, mem_zeroSet, and_assoc]

@[simp] theorem mem_offSet :
    p ∈ offSet S F ↔ p ∈ S ∧ F.value p.1 p.2 ≠ 0 := Finset.mem_filter

theorem singular_le_one (hl : F.noLine) :
    (singularSet S F).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro p q hp hq
  rw [mem_singularSet] at hp hq
  exact singular_unique hl hp.2.1 hp.2.2 hq.2.1 hq.2.2

theorem singular_unmarked (A : Label S d) (hp : p ∈ singularSet S (equation A)) :
    p ∈ S ∧ mark A p = 0 := by
  obtain ⟨hs,_,hn⟩ := mem_singularSet.mp hp
  refine ⟨hs,?_⟩
  have hm : mark A p ≠ 1 := fun h => hn ((mark_iff A p).mp h).2.2
  exact ((rows S d).binary A (mem_indices A) p (Finset.mem_toList.mpr hs)).resolve_right hm

theorem smooth_add_singular (S : Finset Point) (F : Form ℝ) :
    (smoothSet S F).card + (singularSet S F).card = (zeroSet S F).card := by
  have he : (zeroSet S F).filter F.smooth = smoothSet S F := by
    ext p
    simp only [Finset.mem_filter, mem_zeroSet, mem_smoothSet, and_assoc]
  rw [← he]
  exact Finset.card_filter_add_card_filter_not _

theorem zero_add_off (S : Finset Point) (F : Form ℝ) :
    (zeroSet S F).card + (offSet S F).card = S.card :=
  Finset.card_filter_add_card_filter_not _

theorem smooth_complement (S : Finset Point) (F : Form ℝ) :
    (S \ smoothSet S F).card = (offSet S F).card + (singularSet S F).card := by
  rw [Finset.card_sdiff_of_subset (smoothSet_subset S F)]
  have := smooth_add_singular S F
  have := zero_add_off S F
  omega

theorem row_populations (A : Label S d) :
    size A + ((singularSet S (equation A)).card : ℤ) =
      ((zeroSet S (equation A)).card : ℤ) ∧
    ((S \ A.val).card : ℤ) = ((offSet S (equation A)).card : ℤ) +
      ((singularSet S (equation A)).card : ℤ) := by
  unfold size
  rw [← (spec A).2, smooth_complement, ← smooth_add_singular]
  simp only [Nat.cast_add, and_self]

/-- At least three distinct original zeros on a line force the whole
    intersection to consist of smooth original zeros. -/
theorem three_smooth (hf : F.noLine) (hl : IsLine l)
    (h : 3 ≤ (pointsOn (zeroSet S F) l).card) :
    pointsOn (smoothSet S F) l = pointsOn (zeroSet S F) l := by
  ext p
  constructor
  · intro hp
    obtain ⟨hm,hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hs,hz,_⟩ := mem_smoothSet.mp hm
    exact mem_pointsOn.mpr ⟨mem_zeroSet.mpr ⟨hs,hz⟩,hpl⟩
  · intro hp
    obtain ⟨hm,hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hs,hz⟩ := mem_zeroSet.mp hm
    exact mem_pointsOn.mpr ⟨mem_smoothSet.mpr ⟨hs,hz,(three_transverse hf hl h hp).1⟩,hpl⟩

theorem singular_secant (hf : F.noLine) (hl : IsLine l)
    (hp : p ∈ singularSet S F) (hpl : p ∈ l) :
    (pointsOn (zeroSet S F) l).card ≤ 2 := by
  by_contra hc
  obtain ⟨hs,hz,hn⟩ := mem_singularSet.mp hp
  exact hn (three_transverse hf hl (S := S) (by omega)
    (mem_pointsOn.mpr ⟨mem_zeroSet.mpr ⟨hs,hz⟩,hpl⟩)).1

/-- The small-complement test counts all non-smooth originals.
    Its failure gives a bound for originals strictly off the cubic. -/
theorem off_ge_102 (hf : F.noLine) (hn : 559 ≤ S.card) (hk : 0 < (S \ smoothSet S F).card)
    (hs : ¬ Small (smoothSet S F).card (S \ smoothSet S F).card) :
    102 ≤ (offSet S F).card := by
  have h₁ := singular_le_one (S := S) hf
  have h₂ := smooth_add_singular S F
  have h₃ := zero_add_off S F
  rw [smooth_complement] at hk hs
  have he : (S.card : ℤ) - (offSet S F).card - (singularSet S F).card =
      ((smoothSet S F).card : ℤ) := by omega
  have h := OrchardTail.complement (n := S.card) (k := (offSet S F).card)
    (e := (singularSet S F).card) (by omega) (by omega) (by omega) (by
      rw [he]
      simpa only [Nat.cast_add] using hs)
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.singular_le_one
#print axioms Orchard.RealRows.singular_unmarked
#print axioms Orchard.RealRows.row_populations
#print axioms Orchard.RealRows.three_smooth
#print axioms Orchard.RealRows.singular_secant
#print axioms Orchard.RealRows.off_ge_102
