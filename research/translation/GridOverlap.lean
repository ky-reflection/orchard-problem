import research.translation.GridBound
import research.translation.PCut

/-! The two covering numbers are charged to different pencils. All degrees
refer to S. No density hypothesis is imposed on the extracted lattice. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Homogeneous (det lift)
open ProjectiveCubic (Normal det_flip)
variable {S U X Y : Finset Point} {K Δ t J : ℕ} {A B : Finset ℕ} {h v : Rechart}

theorem APcover.defect_overlap (r : APcover h K A U) (c : APcover v K B U)
    (sub : U ⊆ S) (low : ∀ p ∈ U, defectDegree S p ≤ Δ)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0) :
    U.card^6 ≤ (A.card*B.card)^4 * (1536*K^2*(Δ+1)) := by
  rcases Nat.eq_zero_or_pos U.card with e|hz
  · simp [e]
  obtain ⟨M,lat,k⟩ := r.rectangular_lattice c away hz
  calc
    _ = (U.card^3)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left k 2
    _ = (A.card*B.card)^4 * M^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (lat.low_defect sub low)

namespace Pencil

/-- The two local budgets can be used even when only a subset of the
intersection is low-degree. -/
theorem product_overlap (ht : 0 < t)
    (r : APcover h (4*t+1) A X) (c : APcover v (4*t+1) B Y)
    (a : A.card*t ≤ X.card) (b : B.card*t ≤ Y.card)
    (sx : U ⊆ X) (sy : U ⊆ Y) (sub : U ⊆ S)
    (low : ∀ p ∈ U, defectDegree S p ≤ Δ)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0) :
    (U.card*t)^6 ≤ 38400*(X.card*Y.card)^4*(Δ+1) := by
  have e := (APmono r sx).defect_overlap (APmono c sy) sub low away
  have u := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul a b) 4)
    (Nat.pow_le_pow_left (show 4*t+1 ≤ 5*t by omega) 2)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
  calc
    _ = U.card^6 * t^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ e
    _ = 1536 * ((A.card*t*(B.card*t))^4 * (4*t+1)^2) * (Δ+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right (Δ+1) (Nat.mul_le_mul_left 1536 u)
    _ = _ := by ring

variable {O P : Homogeneous}

/-- Subtract a budget for the join of the centres before applying the
rectangular estimate. A larger J simply makes the conclusion weaker. -/
theorem with_join (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4*defects S ≤ J^2)
    (r : APcover h (4*t+1) A X) (c : APcover v (4*t+1) B Y)
    (a : A.card*t ≤ X.card) (b : B.card*t ≤ Y.card)
    (sx : U ⊆ X) (sy : U ⊆ Y) (sub : U ⊆ S)
    (low : ∀ x ∈ U, defectDegree S x ≤ Δ) :
    ((U.card-J)*t)^6 ≤ 38400*(X.card*Y.card)^4*(Δ+1) := by
  let V := U \ joinSet S O P
  have s : V ⊆ U := sdiff_subset
  have away (x) (hx : x ∈ V) : det h.infinity v.infinity (lift x) ≠ 0 := by
    obtain ⟨i,ni,ei⟩ := ph.scale
    obtain ⟨j,nj,ej⟩ := pv.scale
    have k : det O P (lift x) ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub (s hx),e⟩)
    rw [ei,ej,ProjectiveCubic.det_scale_left,det_flip O,ProjectiveCubic.det_scale_left,
      det_flip P O]
    exact mul_ne_zero ni (neg_ne_zero.mpr (mul_ne_zero nj (neg_ne_zero.mpr k)))
  have l : U.card-J ≤ V.card := by
    have eq : V.card + (U ∩ joinSet S O P).card = U.card :=
      card_sdiff_add_card_inter U _
    have le : (U ∩ joinSet S O P).card ≤ J :=
      (card_le_card inter_subset_right).trans (join_bound o p ne hj hd)
    omega
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right t l) 6).trans
    (product_overlap ht r c a b (s.trans sx) (s.trans sy) (s.trans sub)
      (fun x hx => low x (s hx)) away)

theorem active_overlap (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4*defects S ≤ J^2)
    (sx : U ⊆ active S t h) (sy : U ⊆ active S t v)
    (low : ∀ x ∈ U, defectDegree S x ≤ Δ) :
    ((U.card-J)*t)^6 ≤ 38400*((active S t h).card*(active S t v).card)^4*(Δ+1) := by
  obtain ⟨m,a,r⟩ := ap_active ht h S
  obtain ⟨l,b,c⟩ := ap_active ht v S
  exact with_join ht o p ne ph pv hj hd r c (by rwa [card_range]) (by rwa [card_range])
    sx sy (sx.trans (filter_subset _ _)) low

#print axioms ap_active
#print axioms APcover.defect_overlap
#print axioms product_overlap
#print axioms with_join
#print axioms active_overlap
end Pencil
end Orchard.RealRows.TheoremC
