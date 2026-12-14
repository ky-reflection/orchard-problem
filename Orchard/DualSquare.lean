import Orchard.DualInterior

/-!
# A weighted count around each ordinary vertex

A sector with both neighbouring sectors triangular is recorded even
when the opposite side of the sector leads to a nontriangle. If two
surrounded sectors have regular outer corners, they are adjacent,
and all four central sectors are triangular.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

def flanked (S : Finset Point) (p q : Point) :=
  (corners S p q).filter fun A => flip A p ∈ corners S p q ∧ flip A q ∈ corners S p q

def unit (U : Finset (Finset Point)) (A : Finset Point) : ℕ := if A ∈ U then 1 else 0

def orbitSum (p q : Point) (f : Finset Point → ℕ) (A : Finset Point) : ℕ :=
  f A + f (oppositeSector A p q) + f (flip A p) + f (flip A q)

variable {S A : Finset Point} {p q : Point}

theorem orbit_total (hp : p ∈ S) (hq : q ∈ S) {U : Finset (Finset Point)}
    (hu : U ⊆ sectors S p q) : ∑ A ∈ sectors S p q, orbitSum p q (unit U) A = 4*U.card := by
  have hw : ∑ A ∈ sectors S p q, unit U A = U.card := by
    unfold unit
    rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr hu]
  have hx := (sector_sum hp (left_mem_line p q) (unit U)).trans hw
  have hy := (sector_sum hq (right_mem_line p q) (unit U)).trans hw
  have hd : ∑ A ∈ sectors S p q, unit U (oppositeSector A p q) = U.card :=
    (sector_sum hp (left_mem_line p q) (fun A => unit U (flip A q))).trans hy
  unfold orbitSum
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hw,hx,hy,hd]
  omega

theorem square_count (hs : Spans S) (hn : maxLine S + 4 < S.card) (hpq : p ≠ q)
    (ho : pointsOn S (line p q) = {p,q}) (A : Finset Point) :
    14 * orbitSum p q (unit (interiorCorners S p q)) A ≤
      12 + 4 * orbitSum p q (unit (flanked S p q)) A := by
  let I := interiorCorners S p q
  let G := flanked S p q
  let T := corners S p q
  let B := flip A p
  let C := flip A q
  let D := oppositeSector A p q
  have iG : I ⊆ G := by
    intro E he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,(interior_wing hs hn hpq ho he).2⟩
  have opp (E : Finset Point) (he : E ∈ I) : oppositeSector E p q ∉ I := by
    intro h
    obtain ⟨hw,hB,hC⟩ := interior_wing hs hn hpq ho he
    exact opposite_wings hs hn hw (interior_wing hs hn hpq ho h).1 hB hC
  have opp' : B ∈ I → C ∉ I := by simpa only [B,C,oppositeSector,flip_flip] using opp B
  have hA : A ∈ G ↔ A ∈ T ∧ B ∈ T ∧ C ∈ T := mem_filter
  have hB : B ∈ G ↔ B ∈ T ∧ A ∈ T ∧ D ∈ T := by
    simp only [G,T,B,D,flanked,oppositeSector,mem_filter,flip_flip]
  have hC : C ∈ G ↔ C ∈ T ∧ D ∈ T ∧ A ∈ T := by
    simp only [G,T,C,D,flanked,oppositeSector,mem_filter,flip_flip,flip_comm A q p]
  have hD : D ∈ G ↔ D ∈ T ∧ C ∈ T ∧ B ∈ T := by
    simp only [G,T,C,D,B,flanked,oppositeSector,mem_filter,flip_flip,flip_comm (flip A p) q p]
  have indicator {U : Finset (Finset Point)} {E : Finset Point} :
      unit U E = 1 ↔ E ∈ U := by simp [unit]
  have pay (E : Finset Point) : unit I E ≤ unit G E := by
    unfold unit; split_ifs with hi hg; all_goals first | decide | exact (hg (iG hi)).elim
  have pair (E F : Finset Point) (h : E ∈ I → F ∉ I) : unit I E + unit I F ≤ 1 := by
    unfold unit; split_ifs with he hf; all_goals first | decide | exact (h he hf).elim
  have ha := pair A D (opp A)
  have hb := pair B C opp'
  change 14 * (unit I A + unit I D + unit I B + unit I C) ≤
    12 + 4 * (unit G A + unit G D + unit G B + unit G C)
  by_cases h : unit I A + unit I D + unit I B + unit I C ≤ 1
  · have := pay A
    have := pay B
    have := pay C
    have := pay D
    omega
  have had : A ∈ G ∨ D ∈ G := by
    have hh : unit I A = 1 ∨ unit I D = 1 := by omega
    exact hh.imp (fun he => iG (indicator.mp he)) (fun he => iG (indicator.mp he))
  have hbc : B ∈ G ∨ C ∈ G := by
    have hh : unit I B = 1 ∨ unit I C = 1 := by omega
    exact hh.imp (fun he => iG (indicator.mp he)) (fun he => iG (indicator.mp he))
  have h₁ : A ∈ T ∧ D ∈ T := hbc.elim
    (fun h => (hB.mp h).2) (fun h => (hC.mp h).2.symm)
  have h₂ : B ∈ T ∧ C ∈ T := had.elim
    (fun h => (hA.mp h).2) (fun h => (hD.mp h).2.symm)
  rw [indicator.mpr (hA.mpr ⟨h₁.1,h₂⟩), indicator.mpr (hD.mpr ⟨h₁.2,h₂.symm⟩),
    indicator.mpr (hB.mpr ⟨h₂.1,h₁⟩),indicator.mpr (hC.mpr ⟨h₂.2,h₁.symm⟩)]
  omega

theorem weighted_corners (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) :
    14 * (interiorCorners S p q).card ≤ 24 + 4 * (flanked S p q).card := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  have h := sum_le_sum (s := sectors S p q) fun A _ => square_count hs hn hpq ho A
  have hi : interiorCorners S p q ⊆ sectors S p q := (filter_subset _ _).trans (corners_sectors hpq)
  have hg : flanked S p q ⊆ sectors S p q := (filter_subset _ _).trans (corners_sectors hpq)
  rw [← mul_sum,sum_add_distrib,← mul_sum,orbit_total hp hq hi,orbit_total hp hq hg,
    sum_const,smul_eq_mul] at h
  have := sectors_le ho
  omega

end Orchard.Dual

#print axioms Orchard.Dual.square_count
#print axioms Orchard.Dual.weighted_corners
