import Orchard.ArcRealCut
import triples.orchard_deep_cut

/-!
# Exact loss of the cut at a real subset

The loss equals the deficit of the six internal directions from
the cut ceiling. It is also a sum of nonnegative contributions
in a violation. The latter form gives the divisibility by three
used by the table certificates.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration
open OrchardDeepCut (f)

variable {S W : Finset Point}

def deepLoss (S W : Finset Point) : ℤ :=
  (S.card:ℤ)*(S.card-1:ℤ)+f S.card-3*W.card*(S \ W).card-6*(inner S W).card

theorem excess_equation (S : Finset Point) :
    (defects S:ℤ)+3*((triples S:ℤ)-formula S.card-1) = f S.card := by
  have hp : 6*(triples S:ℤ)+2*defects S = (S.card:ℤ)*(S.card-1:ℤ) := by
    rw [← cast_pairs]
    exact_mod_cast (show 6*triples S+2*defects S=pairs S.card from pair_equation S)
  have hf := six_formula S.card
  unfold f
  split <;> split at hf <;> first | contradiction | linarith only [hp,hf]

theorem cut_heavy (hs : W ⊆ S) :
    2*((twos S W).card:ℤ) = (S \ W).card*((W.card:ℤ)-(S \ W).card+1)+
      6*(inner S (S \ W)).card+2*internalDefects S (S \ W)-cut S W := by
  have h₁ := congrArg Nat.cast (α := ℕ) (β := ℤ) (cross_pairs_exact hs)
  have h₂ := internal_pairs S (S \ W)
  rw [inter_eq_right.mpr (show S \ W ⊆ S from sdiff_subset),card_defectBlock_self] at h₂
  have h₃ := congrArg Nat.cast (α := ℕ) (β := ℤ) h₂
  rw [cast_pairs] at h₃
  push_cast at h₁ h₃
  linarith only [h₁,h₃]

theorem deepLoss_eq (hs : W ⊆ S) :
    deepLoss S W = 3*((internalDefects S W:ℤ)+internalDefects S (S \ W))+
      6*(inner S (S \ W)).card+3*((triples S:ℤ)-formula S.card-1) := by
  have h₁ := excess_equation S
  rw [defects_cut hs] at h₁
  have h₂ := internal_pairs S W
  rw [inter_eq_right.mpr hs,card_defectBlock_self] at h₂
  have h₃ := congrArg Nat.cast (α := ℕ) (β := ℤ) h₂
  rw [cast_pairs] at h₃
  push_cast at h₁ h₃
  have hn : (S.card:ℤ) = W.card+((S \ W).card:ℤ) := by
    rw [← Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card hs]
  have h₄ : (S.card:ℤ)*(S.card-1:ℤ) =
      ((W.card:ℤ)+(S \ W).card)*((W.card:ℤ)+(S \ W).card-1) := by rw [hn]
  unfold deepLoss
  linarith only [h₁,h₃,h₄,cut_heavy hs]

theorem Violates.deep_bound (hv : Violates S) :
    (S.card:ℤ)*(S.card-3:ℤ)+2 < 6*(triples S:ℤ) := by
  have hh := Int.ofNat_lt.mpr hv
  have he := six_formula S.card
  split at he <;> linarith only [hh,he]

theorem Violates.deep_nonneg (hv : Violates S) (hs : W ⊆ S) : 0 ≤ deepLoss S W := by
  rw [deepLoss_eq hs]
  have := Int.ofNat_lt.mpr hv
  omega

end Orchard

#print axioms Orchard.excess_equation
#print axioms Orchard.cut_heavy
#print axioms Orchard.deepLoss_eq
#print axioms Orchard.Violates.deep_nonneg
