import Orchard.DualRimRate

/-!
# The two lateral sectors pay twelve together
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {p q : Point}

def rimSector (S : Finset Point) (p q : Point) (A : Finset Point) : ℕ :=
  if A ∈ beside S p q then rimRate S A else 0

theorem flanked_rim (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ flanked S p q) : rimSector S p q A = 17 := by
  have hc : (pointsOn S (line p q)).card = 2 := by simp [ho,hpq]
  have hg : A ∈ guarded S := mem_biUnion.mpr ⟨line p q,
    mem_ordinaryLines.mpr ⟨⟨p,q,hpq,rfl⟩,hc⟩,
    mem_filter.mpr ⟨flanked_broken hpq hc ha,p,q,hpq,rfl,ha⟩⟩
  have ht : A ∈ beside S p q :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,.inl (mem_filter.mp ha).2.1⟩
  rw [rimSector,ite_eq_left ht,rimRate,ite_eq_left hg]

theorem rim_middle (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ interiorCorners S p q) :
    29 ≤ orbitSum p q (rimSector S p q) A := by
  obtain ⟨_,hb,hc⟩ := interior_wing hs hn hpq ho ha
  have h := (mem_filter.mp ha).1
  have hg := flanked_rim hpq ho (A := A) (mem_filter.mpr ⟨h,hb,hc⟩)
  unfold orbitSum
  by_cases hd : Tri S (oppositeSector A p q)
  · have ht : flip (flip A p) q ∈ corners S p q :=
      corners_swap (sector_flip_tri hpq.symm (pair_reverse hpq ho) (corners_swap hb) hd)
    have h' := flanked_rim hpq ho (A := flip A p)
      (mem_filter.mpr ⟨hb,by rwa [flip_flip],ht⟩)
    omega
  have hbt : flip A p ∈ beside S p q :=
    mem_filter.mpr ⟨hb,.inl (by rwa [flip_flip])⟩
  have hct : flip A q ∈ beside S p q :=
    mem_filter.mpr ⟨hc,.inr (by rwa [flip_flip])⟩
  have ht := rim_pair_sum hs hn hpq ho ha hd
  rw [show rimSector S p q (flip A p) = rimRate S (flip A p) from ite_eq_left hbt,
    show rimSector S p q (flip A q) = rimRate S (flip A q) from ite_eq_left hct]
  omega

theorem rim_square (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) (A : Finset Point) :
    37 * orbitSum p q (unit (interiorCorners S p q)) A ≤
      8 + orbitSum p q (rimSector S p q) A := by
  let I := interiorCorners S p q
  let G := flanked S p q
  let w := rimSector S p q
  have pay (E : Finset Point) : 17 * unit G E ≤ w E := by
    by_cases hg : E ∈ G
    · rw [unit,ite_eq_left hg,show w E = 17 from flanked_rim hpq ho hg]
    rw [unit,ite_eq_right hg,mul_zero]
    exact Nat.zero_le _
  have h₀ : 17 * orbitSum p q (unit G) A ≤ orbitSum p q w A := by
    simp only [orbitSum,mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pay _) (pay _)) (pay _)) (pay _)
  have h₁ := square_count hs hn hpq ho A
  change 14 * orbitSum p q (unit I) A ≤ 12 + 4 * orbitSum p q (unit G) A at h₁
  change 37 * orbitSum p q (unit I) A ≤ 8 + orbitSum p q w A
  by_cases he : orbitSum p q (unit I) A = 1
  · suffices 29 ≤ orbitSum p q w A by omega
    by_contra! h
    have zero (E : Finset Point) (hh : orbitSum p q w E = orbitSum p q w A) :
        unit I E = 0 := by
      apply ite_eq_right
      intro hm
      have hu : 29 ≤ orbitSum p q w E := rim_middle hs hn hpq ho hm
      omega
    rw [orbitSum,zero _ rfl,zero _ (orbit_p _ _ _ _),zero _ (orbit_q _ _ _ _),
      zero (oppositeSector A p q) (by unfold oppositeSector; rw [orbit_q,orbit_p])] at he
    omega
  by_cases hi : 2 ≤ orbitSum p q (unit I) A
  · have hg : 4 ≤ orbitSum p q (unit G) A := by omega
    omega
  omega

theorem rim_total (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) :
    37 * (interiorCorners S p q).card ≤ 16 + ∑ A ∈ beside S p q, rimRate S A := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  let w := rimSector S p q
  let V := sectors S p q
  let r := ∑ A ∈ beside S p q, rimRate S A
  have hi : interiorCorners S p q ⊆ V := (filter_subset _ _).trans (corners_sectors hpq)
  have ht : beside S p q ⊆ V := (filter_subset _ _).trans (corners_sectors hpq)
  have hw : ∑ A ∈ V, w A = r := by
    unfold w rimSector
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
  have hx := (sector_sum hp (left_mem_line p q) w).trans hw
  have hy := (sector_sum hq (right_mem_line p q) w).trans hw
  have hd : ∑ A ∈ V, w (oppositeSector A p q) = r :=
    (sector_sum hp (left_mem_line p q) (fun A => w (flip A q))).trans hy
  have hh := sum_le_sum (s := V) fun A _ => rim_square hs hn hpq ho A
  rw [← mul_sum,orbit_total hp hq hi,sum_add_distrib,sum_const,smul_eq_mul] at hh
  have he : ∑ A ∈ V, orbitSum p q w A = 4*r := by
    unfold orbitSum
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hw,hx,hy,hd]
    omega
  change _ ≤ V.card * 8 + ∑ A ∈ V, orbitSum p q w A at hh
  have hc : V.card ≤ 8 := sectors_le ho
  change _ ≤ 16 + r
  omega

end Orchard.Dual

#print axioms Orchard.Dual.rim_square
#print axioms Orchard.Dual.rim_total
