import Orchard.DualFlanked

/-!
# Counting sectors with at least one triangular neighbour at the crossing

A surrounded sector forces itself and both its neighbours into
this count. Two such sectors in one square already force four
flanked sectors by the weighted estimate.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

def beside (S : Finset Point) (p q : Point) :=
  (corners S p q).filter fun A => flip A p ∈ corners S p q ∨ flip A q ∈ corners S p q

variable {S A : Finset Point} {p q : Point}

theorem orbit_p (p q : Point) (f : Finset Point → ℕ) (A : Finset Point) :
    orbitSum p q f (flip A p) = orbitSum p q f A := by
  simp only [orbitSum,oppositeSector,flip_flip]
  omega

theorem orbit_q (p q : Point) (f : Finset Point → ℕ) (A : Finset Point) :
    orbitSum p q f (flip A q) = orbitSum p q f A := by
  simp only [orbitSum,oppositeSector,flip_flip,flip_comm A q p]
  omega

theorem beside_three (ha : A ∈ flanked S p q) :
    3 ≤ orbitSum p q (unit (beside S p q)) A := by
  obtain ⟨h,hp,hq⟩ := mem_filter.mp ha
  have h₀ : A ∈ beside S p q := mem_filter.mpr ⟨h,.inl hp⟩
  have h₁ : flip A p ∈ beside S p q := mem_filter.mpr ⟨hp,.inl (by rwa [flip_flip])⟩
  have h₂ : flip A q ∈ beside S p q := mem_filter.mpr ⟨hq,.inr (by rwa [flip_flip])⟩
  simp only [orbitSum,unit,h₀,h₁,h₂,ite_true]
  omega

theorem beside_count (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) (A : Finset Point) :
    34 * orbitSum p q (unit (interiorCorners S p q)) A ≤ 14 +
      11 * orbitSum p q (unit (flanked S p q)) A + 3 * orbitSum p q (unit (beside S p q)) A := by
  let I := interiorCorners S p q
  let G := flanked S p q
  let T := beside S p q
  have sub : G ⊆ T := by
    intro E h
    obtain ⟨hc,hp,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hc,.inl hp⟩
  have cost (E : Finset Point) : unit G E ≤ unit T E := by
    unfold unit; split_ifs with h h'; all_goals first | decide | exact (h' (sub h)).elim
  have mono : orbitSum p q (unit G) A ≤ orbitSum p q (unit T) A := by
    unfold orbitSum
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cost _) (cost _)) (cost _)) (cost _)
  have cap : orbitSum p q (unit G) A ≤ 4 := by
    have hu (E : Finset Point) : unit G E ≤ 1 := by unfold unit; split <;> decide
    unfold orbitSum
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hu _) (hu _)) (hu _)) (hu _)
  have h₀ := square_count hs hn hpq ho A
  change 14 * orbitSum p q (unit I) A ≤ 12 + 4 * orbitSum p q (unit G) A at h₀
  change 34 * orbitSum p q (unit I) A ≤ 14 + 11 * orbitSum p q (unit G) A +
    3 * orbitSum p q (unit T) A
  by_cases h : 3 ≤ orbitSum p q (unit T) A
  · by_cases h' : orbitSum p q (unit I) A ≤ 1
    · by_cases h'' : 1 ≤ orbitSum p q (unit G) A <;> omega
    · omega
  have empty (E : Finset Point) (he : orbitSum p q (unit T) E = orbitSum p q (unit T) A) :
      unit G E = 0 := by
    unfold unit
    rw [ite_eq_right (show E ∉ G from fun hg => h (he ▸ beside_three hg))]
  have hz : orbitSum p q (unit G) A = 0 := by
    rw [orbitSum,empty A rfl,empty (flip A p) (orbit_p _ _ _ _),
      empty (flip A q) (orbit_q _ _ _ _),empty (oppositeSector A p q)
        (by unfold oppositeSector; rw [orbit_q,orbit_p])]
  omega

theorem beside_weight (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) :
    34 * (interiorCorners S p q).card ≤ 28 + 11 * (flanked S p q).card +
      3 * (beside S p q).card := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  have h := sum_le_sum (s := sectors S p q) fun A _ => beside_count hs hn hpq ho A
  have hi : interiorCorners S p q ⊆ sectors S p q := (filter_subset _ _).trans (corners_sectors hpq)
  have hg : flanked S p q ⊆ sectors S p q := (filter_subset _ _).trans (corners_sectors hpq)
  have ht : beside S p q ⊆ sectors S p q := (filter_subset _ _).trans (corners_sectors hpq)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,orbit_total hp hq hi,
    orbit_total hp hq hg,orbit_total hp hq ht,sum_const,smul_eq_mul] at h
  have := sectors_le ho
  omega

end Orchard.Dual

#print axioms Orchard.Dual.beside_count
#print axioms Orchard.Dual.beside_weight
