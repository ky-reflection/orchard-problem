import research.translation.SecondCount

/-! Second extremum among real configurations that are not complete cosets. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open Rigidity ProjectiveCubic

def Noncomplete (S : Finset Point) := ¬ ∃ C : Curve, ∃ o : Pt C, Complete S C o

def bonus (n : ℕ) := 1 + 2 * Nat.gcd 3 (n+1) + 3 * Nat.gcd 4 (n+1)

def target (n : ℕ) := (n*n + bonus n - 4*n)/6

theorem gcd_three (m : ℕ) :
    Nat.gcd 3 m = if (m:ℤ) % 3 = 0 then 3 else 1 := by
  by_cases h : 3 ∣ m
  · rw [Nat.gcd_eq_left h,ite_eq_left (by omega)]
  rw [(Nat.prime_three.coprime_iff_not_dvd.mpr h).gcd_eq_one,ite_eq_right (by omega)]

theorem gcd_four (m : ℕ) :
    Nat.gcd 4 m = if m%4 = 0 then 4 else if m%2 = 0 then 2 else 1 := by
  rw [Nat.gcd_rec]
  have : m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> norm_num <;> omega

theorem scaled (n : ℕ) (hn : 4 ≤ n) :
    6 * target n + 4*n = n*n + bonus n := by
  have hf := six_formula (n+1)
  push_cast at hf
  rw [show ((n:ℤ)+1)*((n:ℤ)+1) = ↑(n*n) + 2*(n:ℤ)+1 by push_cast; ring] at hf
  have := Nat.mul_le_mul_left n hn
  unfold target bonus
  rw [gcd_three,gcd_four]
  split_ifs <;> omega

def Optimal (S : Finset Point) :=
  ∃ (C : Curve) (o : Pt C),
    letI := asGroup o (medial C)
    let A := S.image (label o)
    let k := star o o
    smoothSet S C.F = S ∧ ∃ (B : Finset (Pt C)) (h : Pt C),
      CompletionClosed k B ∧ A ⊆ B ∧ B \ A = {h} ∧
      (flexes k B).card = Nat.gcd 3 B.card ∧
      (fibre k B h).card = Nat.gcd 4 B.card ∧ k - (h+h) ≠ h

variable {S : Finset Point} {C : Curve} {o : Pt C}

theorem optimal_of_hole (hn : 4 ≤ S.card) (hh : OneHole S C o) :
    triples S ≤ target S.card ∧ (triples S = target S.card → Optimal S) := by
  let _ := asGroup o (medial C)
  obtain ⟨hw,B,hc,hs,hr⟩ := hh
  obtain ⟨h,hh⟩ := card_eq_one.mp hr
  have hm : GroupModel S (star o o) (label o) := by
    have := group_model o (medial C) S
    rwa [hw] at this
  have he := erase_count hc hs hh
  rw [← hm.count,hm.card_labels] at he
  have hcard := card_sdiff_add_card_eq_card hs
  rw [hm.card_labels,hh,card_singleton] at hcard
  have hB : B.card = S.card + 1 := by omega
  have h₃ := hc.card_flexes_le_gcd (flexes_le_three o (medial C) B)
  have h₂ := fibre_bound hc (twice_le_four o (medial C) B) h
  have hsc := scaled S.card hn
  unfold bonus at hsc
  rw [← hB] at hsc
  refine ⟨by omega,fun ht => ⟨C,o,hw,B,h,hc,hs,hh,by omega,by omega,?_⟩⟩
  intro hbad
  rw [eps,ite_eq_left hbad] at he
  omega

theorem optimal_value (hn : 4 ≤ S.card) (ho : Optimal S) : triples S = target S.card := by
  obtain ⟨C,o,hw,B,h,hc,hs,hh,h₃,h₂,hne⟩ := ho
  let _ := asGroup o (medial C)
  have hm : GroupModel S (star o o) (label o) := by
    have := group_model o (medial C) S
    rwa [hw] at this
  have he := erase_count hc hs hh
  rw [← hm.count,hm.card_labels,h₃,h₂,eps,ite_eq_right hne] at he
  have hcard := card_sdiff_add_card_eq_card hs
  rw [hm.card_labels,hh,card_singleton] at hcard
  have hB : B.card = S.card + 1 := by omega
  have hsc := scaled S.card hn
  unfold bonus at hsc
  rw [← hB] at hsc
  omega

theorem second_upper (hn : 50000 ≤ S.card) (hs : Noncomplete S) :
    triples S ≤ target S.card ∧ (triples S = target S.card ↔ Optimal S) := by
  have hd : S.card < defects S := lt_of_not_ge fun h => hs (strong_orchard (by omega) h)
  by_cases h : 2 * defects S ≤ 3*S.card
  · obtain ⟨C,o,hh⟩ := (second_band hn).mp ⟨hd,h⟩
    obtain ⟨hu,he⟩ := optimal_of_hole (by omega) hh
    exact ⟨hu,he,optimal_value (by omega)⟩
  have hp := pair_equation S
  rw [Nat.mul_sub_one] at hp
  have := Nat.le_mul_self S.card
  have := scaled S.card (by omega)
  exact ⟨by omega,fun he => by omega,optimal_value (by omega)⟩

#print axioms scaled
#print axioms second_upper
end Orchard.RealRows.Second
