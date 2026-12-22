import Orchard.ArcCircle
import Orchard.ArcAllowance

/-!
# The allowance when both gaps return to one string

The second string either fits in a complete disjoint orbit, or
the reciprocal lengths at both ends are limited by missing labels.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {n r m x y i j A u T B k l s : ℕ}

def arcMixedAt (A m u T B s i : ℕ) :=
  if 2*(m+s-1) ≤ A then (T-B)+clipValue T B (A/4)
  else clipValue T B ((m+u)/2) + arcEnd m u T B i

theorem arcMixedAt_rev (hij : i+j+1=m) :
    arcMixedAt A m u T B s j = arcMixedAt A m u T B s i := by
  unfold arcMixedAt arcEnd
  rw [show m-1-i=j by omega,show m-1-j=i by omega,min_comm i j]

theorem arc_mixed_pair (hn : ArcWidth X P Q R δ n) (hr : ArcWidth X P R Q δ r)
    (hx : Arm X P Q δ (k+i)) (hy : Arm X P Q (-δ) (l+j))
    (hx' : ∀ t ≤ k+i, P+t • δ ≠ R) (hy' : ∀ t ≤ l+j, P+t • (-δ) ≠ R)
    (hi : ∀ t ≤ i, R+t • δ ∈ X) (hj : ∀ t ≤ j, R+t • (-δ) ∈ X)
    (hf : FreeStep δ m) (hij : i+j+1 = m)
    (ha : X.card ≤ A) (hu : 2*m+u = A) (hm : u < m)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : k+l ≤ u+1) :
    clipValue T B n + clipValue T B r ≤ arcMixedAt A m u T B (k+l) i := by
  have h₂ : 2*r ≤ k+i+(l+j) := by
    by_cases hz : r = 0
    · omega
    obtain ⟨a,b,ha,hb,hc⟩ := hr hz
    have := ha.before_double hx.ends
    have := hb.before_double hy.ends
    omega
  unfold arcMixedAt
  split
  · unfold clipValue
    omega
  rename_i hbig
  have h₁ : n ≤ 2*min i j+u-1 := by
    by_cases hz : n = 0
    · omega
    obtain ⟨a,b,ha',hb',hc⟩ := hn hz
    have ho := hx.circuit hy hx' hy' hf (by omega) (by omega)
    have h₁ := ho.interval ha'.back hi
    have h₂ := ho.neg.interval hb'.back hj
    have h₃ := ha'.before_row hx.ends
    have h₄ := hb'.before_row hy.ends
    omega
  unfold arcEnd
  rw [show m-1-i=j by omega]
  unfold clipValue
  omega

theorem arc_mixed_sum (hs : 4 ≤ s) (ha : 2*m+u = A) :
    ∑ i ∈ range m, arcMixedAt A m u T B s i ≤ arcMixed A m u T B := by
  by_cases he : 2*(m+s-1) ≤ A
  · apply le_trans _ (le_max_left _ _)
    have hu : 6 ≤ u := by omega
    simp only [arcMixedAt,ite_eq_left he,ite_eq_left hu,sum_const,smul_eq_mul,card_range]
    exact le_rfl
  apply le_trans _ (le_max_right _ _)
  simp only [arcMixedAt,ite_eq_right he,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    Clip.sum_range]
  exact le_rfl

end Orchard.RealRows

#print axioms Orchard.RealRows.arc_mixed_pair
#print axioms Orchard.RealRows.arc_mixed_sum
