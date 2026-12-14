import Orchard.DualBankRate

/-!
# One square and the prices of its lateral sectors
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {p q : Point}

theorem middle_rate (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ interiorCorners S p q) :
    25 ≤ orbitSum p q (sectorRate S p q) A := by
  obtain ⟨_,hb,hc⟩ := interior_wing hs hn hpq ho ha
  have h := (mem_filter.mp ha).1
  have hg := guarded_rate hpq ho (A := A) (mem_filter.mpr ⟨h,hb,hc⟩)
  unfold orbitSum
  by_cases hd : Tri S (oppositeSector A p q)
  · have ht : flip (flip A p) q ∈ corners S p q :=
      corners_swap (sector_flip_tri hpq.symm (pair_reverse hpq ho) (corners_swap hb) hd)
    have h' := guarded_rate hpq ho (A := flip A p)
      (mem_filter.mpr ⟨hb,by rwa [flip_flip],ht⟩)
    omega
  have := paired_sum hs hn hpq ho ha hd
  omega

theorem bank_square (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) (A : Finset Point) :
    37 * orbitSum p q (unit (interiorCorners S p q)) A ≤
      12 + orbitSum p q (sectorRate S p q) A := by
  let I := interiorCorners S p q
  let G := flanked S p q
  let w := sectorRate S p q
  have pay (E : Finset Point) : 17 * unit G E ≤ w E := by
    by_cases hg : E ∈ G
    · rw [unit,ite_eq_left hg,show w E = 17 from guarded_rate hpq ho hg]
    rw [unit,ite_eq_right hg,mul_zero]
    exact Nat.zero_le _
  have h₀ : 17 * orbitSum p q (unit G) A ≤ orbitSum p q w A := by
    simp only [orbitSum,mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pay _) (pay _)) (pay _)) (pay _)
  have h₁ := square_count hs hn hpq ho A
  change 14 * orbitSum p q (unit I) A ≤ 12 + 4 * orbitSum p q (unit G) A at h₁
  change 37 * orbitSum p q (unit I) A ≤ 12 + orbitSum p q w A
  by_cases he : orbitSum p q (unit I) A = 1
  · suffices 25 ≤ orbitSum p q w A by omega
    by_contra! h
    have zero (E : Finset Point) (hh : orbitSum p q w E = orbitSum p q w A) :
        unit I E = 0 := by
      apply ite_eq_right
      intro hm
      have hu : 25 ≤ orbitSum p q w E := middle_rate hs hn hpq ho hm
      omega
    rw [orbitSum,zero _ rfl,zero _ (orbit_p _ _ _ _),zero _ (orbit_q _ _ _ _),
      zero (oppositeSector A p q) (by unfold oppositeSector; rw [orbit_q,orbit_p])] at he
    omega
  by_cases hi : 2 ≤ orbitSum p q (unit I) A
  · have hg : 4 ≤ orbitSum p q (unit G) A := by omega
    omega
  omega

theorem bank_total (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) :
    37 * (interiorCorners S p q).card ≤ 24 + ∑ A ∈ beside S p q, bankRate S A := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  let w := sectorRate S p q
  let V := sectors S p q
  let r := ∑ A ∈ beside S p q, bankRate S A
  have hi : interiorCorners S p q ⊆ V := (filter_subset _ _).trans (corners_sectors hpq)
  have ht : beside S p q ⊆ V := (filter_subset _ _).trans (corners_sectors hpq)
  have hw : ∑ A ∈ V, w A = r := by
    unfold w sectorRate
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
  have hx := (sector_sum hp (left_mem_line p q) w).trans hw
  have hy := (sector_sum hq (right_mem_line p q) w).trans hw
  have hd : ∑ A ∈ V, w (oppositeSector A p q) = r :=
    (sector_sum hp (left_mem_line p q) (fun A => w (flip A q))).trans hy
  have hh := sum_le_sum (s := V) fun A _ => bank_square hs hn hpq ho A
  rw [← mul_sum,orbit_total hp hq hi,sum_add_distrib,sum_const,smul_eq_mul] at hh
  have he : ∑ A ∈ V, orbitSum p q w A = 4*r := by
    unfold orbitSum
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hw,hx,hy,hd]
    omega
  change _ ≤ V.card * 12 + ∑ A ∈ V, orbitSum p q w A at hh
  have hc : V.card ≤ 8 := sectors_le ho
  change _ ≤ 24 + r
  omega

end Orchard.Dual

#print axioms Orchard.Dual.bank_square
#print axioms Orchard.Dual.bank_total
