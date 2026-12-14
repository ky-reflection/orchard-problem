import Orchard.CleanTail

/-!
# Rounding the exterior price before summation

The same constant saving that bounds the minimum pivot price also
remains available when the pivot set is split by a cubic.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {C m : ℤ} {F : Form ℝ} {p : Point}

namespace System

variable (c : System S)

theorem outside_price {b J : ℤ} (hout : ∀ p ∈ offSet S F, b ≤ (c.pivot p).charge) (hm : 0 ≤ m)
    (hC : m ≤ C) (hg : ∀ p ∈ S, p ∉ highPoints S → m ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge + J ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    b * (offSet S F).card + m * (zeroSet S F).card + J ≤ C * (S.card : ℤ) := by
  let A := zeroSet S F \ highPoints S
  let B := offSet S F
  have ha : ∑ _p ∈ A, m ≤ ∑ p ∈ A, (c.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hp
    exact hg p (mem_zeroSet.mp hz).1 hn
  have hk : ∑ _p ∈ B, b ≤ ∑ p ∈ B, (c.pivot p).charge :=
    sum_le_sum fun _ h => hout _ h
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_offSet.mp hq).2 (mem_zeroSet.mp (mem_sdiff.mp hp).1).2
  have hs : A ∪ B ⊆ S := union_subset (sdiff_subset.trans (filter_subset _ _)) (filter_subset _ _)
  have hu := add_le_add_left (c.subset_charge hs) J
  rw [sum_union hd] at hu
  rw [sum_const,nsmul_eq_mul] at ha
  rw [sum_const,nsmul_eq_mul] at hk
  have hsize : ((zeroSet S F).card : ℤ) ≤ A.card + ((highPoints S).card : ℤ) := by
    have hh := card_sdiff_add_card_inter (zeroSet S F) (highPoints S)
    have hi := card_le_card (inter_subset_right (s₁ := zeroSet S F) (s₂ := highPoints S))
    unfold A
    omega
  have h₁ := Int.mul_le_mul_of_nonneg_left hsize hm
  have h₂ := Int.mul_le_mul_of_nonneg_right hC (show 0 ≤ ((highPoints S).card : ℤ) by omega)
  unfold B at *
  linarith only [ha,hk,hu,h₁,h₂,hb]

theorem exterior_round (hf : F.full) (hl : F.noLine) (hp : p ∈ offSet S F) :
    (8 * ((zeroSet S F).card : ℤ) + 8) / 9 ≤ (c.pivot p).charge := by
  have := c.exterior hf hl hp
  have := (c.pivot p).holes_nn
  unfold Pivot.charge
  omega

theorem rounded_price {J : ℤ} (hf : F.full) (hl : F.noLine) (hm : 0 ≤ m)
    (hC : m ≤ C) (hg : ∀ p ∈ S, p ∉ highPoints S → m ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge + J ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    ((8 * ((zeroSet S F).card : ℤ) + 8) / 9) * (offSet S F).card +
      m * (zeroSet S F).card + J ≤ C * (S.card : ℤ) :=
  c.outside_price (fun _ => c.exterior_round hf hl) hm hC hg hb

end System
end Orchard.RealRows

#print axioms Orchard.RealRows.System.outside_price
#print axioms Orchard.RealRows.System.exterior_round
#print axioms Orchard.RealRows.System.rounded_price
