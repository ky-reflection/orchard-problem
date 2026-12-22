import Orchard.OddHalf
import Mathlib.Tactic.Linarith

/-!
Packing obstruction for local models made of overlapping nine-point planes.
E contains ordered pairs whose prescribed completion was retained.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.ShortOrbit

theorem nine {U : Finset Point} (hn : U.card = 9) : triples U ≤ 10 := by
  by_contra! h
  have hp := pair_equation U
  rw [hn] at hp
  have hh : highLines U = ∅ := no_high_of_small_surplus (by omega)
  have ho := Small.ordinary_half_odd_strict (m := 3) hn (by decide) hh
  rw [defects_eq_ordinary hh] at hp
  omega

theorem packing {P : Finset (Finset Point)} {E : Finset (Point × Point)} {r : ℕ}
    (hs : ∀ U ∈ P, U.card = 9)
    (hm : ∀ z ∈ E, r ≤ (P.filter fun U => z ∈ U.offDiag).card)
    (he : ∀ U ∈ P, ∀ z ∈ E, z ∈ U.offDiag → line z.1 z.2 ∈ tripleLines U) :
    E.card * r ≤ P.card * 60 := by
  have hlocal (U : Finset Point) (hu : U ∈ P) :
      (E.filter fun z => z ∈ U.offDiag).card ≤ 60 := by
    have h : (E.filter fun z => z ∈ U.offDiag) ⊆ linePairs U (tripleLines U) := by
      intro z hz
      obtain ⟨hm',hd⟩ := mem_filter.mp hz
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hd
      exact mem_linePairs.mpr ⟨hx,hy,hxy,he U hu z hm' hd⟩
    have hb := card_le_card h
    rw [← six_mul_triples] at hb
    have := nine (hs U hu)
    omega
  have h₁ := sum_le_sum hm
  have h₂ := sum_le_sum hlocal
  rw [sum_const, smul_eq_mul] at h₁ h₂
  simp only [card_filter] at h₁ h₂
  rw [sum_comm] at h₁
  exact h₁.trans h₂

theorem fraction {P : Finset (Finset Point)} {E : Finset (Point × Point)} {r n : ℕ}
    (hs : ∀ U ∈ P, U.card = 9) (hr : 0 < r)
    (hm : ∀ z ∈ E, r ≤ (P.filter fun U => z ∈ U.offDiag).card)
    (he : ∀ U ∈ P, ∀ z ∈ E, z ∈ U.offDiag → line z.1 z.2 ∈ tripleLines U)
    (hcount : P.card * 72 = n * (n-1) * r) :
    6 * E.card ≤ 5 * (n * (n-1)) := by
  apply Nat.le_of_mul_le_mul_right _ hr
  nlinarith [packing hs hm he]

end Orchard.RealRows.ShortOrbit

#print axioms Orchard.RealRows.ShortOrbit.nine
#print axioms Orchard.RealRows.ShortOrbit.fraction
