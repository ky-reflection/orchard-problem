import research.translation.SecondSpectrum
import research.translation.DeletionMaximum
import research.translation.HoleUnique

/-! Numerical support of the real orchard defect up to 3n/2. The second
band is cut out by the sharp endpoint and the pair-count congruence. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second

theorem defect_spectrum (n d : ℕ) (hn : 50000 ≤ n) :
    (∃ S : Finset Point, S.card = n ∧ defects S = d ∧ 2*d ≤ 3*n) ↔
      d + Nat.gcd 3 n = n ∨ (3 ∣ n ∧ d = n) ∨
      (n < d ∧ 2*d ≤ 3*n ∧ 3*n ≤ 2*d + bonus n ∧ 6 ∣ n*n - n - 2*d) := by
  have hlarge := Nat.mul_le_mul_left n (show 4 ≤ n by omega)
  have hsc := scaled n (by omega)
  constructor
  · rintro ⟨S,hs,hd,hu⟩
    by_cases hc : d ≤ n
    · have := (complete_spectrum n d (by omega)).mp ⟨S,hs,hd,hc⟩
      tauto
    have ht := ((second_spectrum n (triples S) hn).mp ⟨S,hs,by omega,by omega,rfl⟩).2
    have hp := pair_equation S
    rw [hs,hd,Nat.mul_sub_one] at hp
    exact .inr (.inr ⟨by omega,hu,by omega,triples S,by omega⟩)
  intro h
  rcases or_assoc.mpr h with hc|⟨hl,hu,hb,t,ht⟩
  · obtain ⟨S,hs,hd,h'⟩ := (complete_spectrum n d (by omega)).mpr hc
    exact ⟨S,hs,hd,by omega⟩
  obtain ⟨S,hs,_,_,he⟩ := (second_spectrum n t hn).mpr ⟨by omega,by omega⟩
  have hp := pair_equation S
  rw [hs,he,Nat.mul_sub_one] at hp
  exact ⟨S,hs,by omega,hu⟩

theorem above_second {S : Finset Point} (hn : 50000 ≤ S.card)
    (ht : target S.card < triples S) :
    ∃ C : ProjectiveCubic.Curve, ∃ o : ProjectiveCubic.Pt C, Rigidity.Complete S C o := by
  by_contra h
  exact ht.not_ge (second_upper hn h).1

theorem sharp_nineteen (n : ℕ) (hn : 14 ≤ n) (h : 12 ∣ n+1) :
    ∃ S : Finset Point, S.card = n ∧ 2*defects S + 19 = 3*n := by
  obtain ⟨S,hs,ht⟩ := attain n hn
  have hp := pair_equation S
  rw [hs,ht,Nat.mul_sub_one] at hp
  have := Nat.le_mul_self n
  have hsc := scaled n (by omega)
  rw [bonus,gcd_three,gcd_four] at hsc
  exact ⟨S,hs,by split_ifs at hsc <;> omega⟩

#print axioms noncomplete_maximum
#print axioms above_second
#print axioms defect_spectrum
#print axioms sharp_nineteen
#print axioms deletion_maximum
open ProjectiveCubic

def Missing (S : Finset Point) (p : Homogeneous) : Prop :=
  ∃ (C : Curve) (o : Pt C) (B : Finset (Pt C)) (h : Pt C),
    Parent S o B ∧ B \ S.image (label o) = {h} ∧ h.rep = p

theorem unique_hole {S : Finset Point} (hn : 50000 ≤ S.card)
    (hd : S.card < defects S) (hu : 2*defects S ≤ 3*S.card) :
    ∃! p, Missing S p := by
  obtain ⟨C,o,hw,B,hc,hs,hr⟩ := (Rigidity.second_band hn).mp ⟨hd,hu⟩
  have h : Parent S o B := ⟨hw,hc,hs,by omega⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp hr
  refine ⟨x.rep,⟨C,o,B,x,h,hx,rfl⟩,?_⟩
  rintro p ⟨E,e,T,y,g,hy,rfl⟩
  have he := (parent_unique g h (by omega)).2.2
  simpa [hx,hy] using he

#print axioms unique_hole

end Orchard.RealRows.Second
