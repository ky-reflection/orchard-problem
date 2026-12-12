import triples.orchard_near

namespace OrchardNear
open OrchardLosses
set_option maxHeartbeats 9000000

theorem price_clear (J m k w S b v L : Int) (hw : 450 ≤ w) (hv : 0 ≤ v)
    (hJ : 40*m*k+45*S+360*b+36*v ≤ 45*J)
    (hL : m*(m-1) ≤ L+S) (hM : 15*L ≤ w*b+45*v) :
    S ≤ ((9*J-8*m*k)*w - 1080*m*(m-1))/(9*(w-120)) := by
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < 9*(w-120))).2
  have ha := Int.mul_nonneg (show 0 ≤ w by omega)
    (show 0 ≤ 45*J-(40*m*k+45*S+360*b+36*v) by omega)
  have hb := Int.mul_nonneg (show 0 ≤ 36*w-16200 by omega) hv
  have he : 5*((9*J-8*m*k)*w-1080*m*(m-1)-S*(9*(w-120))) =
      w*(45*J-(40*m*k+45*S+360*b+36*v)) + 360*(w*b+45*v-15*L) +
      (36*w-16200)*v + 5400*(L+S-m*(m-1)) := by grind
  omega

def Cover (n k : Int) : Prop :=
  let m := n-k
  ∃ S b v L : Int, max 0 (k*(m-k+1)) ≤ S ∧ S ≤ m*k+E n ∧ 0 ≤ v ∧
    40*m*k+45*S+360*b+36*v ≤ 45*J8 n ∧ m*(m-1) ≤ L+S ∧ 15*L ≤ W n m*b+45*v

theorem cover_bound (n k : Int) (hm : 161 ≤ n-k) (h : Cover n k) :
    max 0 (k*(n-k-k+1)) ≤ bound n k := by
  obtain ⟨S,b,v,L,hS,_,hv,hJ,hL,hM⟩ := h
  have hw : 450 ≤ W n (n-k) := by unfold W; split <;> omega
  exact Int.le_trans hS (price_clear _ _ _ _ _ _ _ _ hw hv hJ hL hM)

theorem classify (n k : Int) (hn : 267 ≤ n) (hk : 1 ≤ k)
    (ha : k ≤ highest n) (hc : 4 ≤ k → Cover n k) :
    Small (n-k) k ∨ verified n k = true := by
  unfold highest at ha
  by_cases h : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,h⟩) hk)
  by_cases h' : 559 ≤ n
  · exact Or.inl (covers_small n k (Or.inr ⟨h',by split at ha <;> omega⟩) hk)
  have h₁ := List.all_eq_true.mp scan n (belongs hn (by omega))
  have h₂ := List.all_eq_true.mp h₁ k (belongs (by omega) ha)
  have hb := cover_bound n k (by split at ha <;> omega) (hc (by omega))
  unfold check at h₂
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h₂
  rcases h₂ with (yes|no)|good
  · exact Or.inl yes
  · omega
  · exact Or.inr good

theorem information (n k m : Int) (hm : m = n-k) (hv : verified n k = true) :
    200 ≤ m ∧ 0 ≤ E n ∧ E n < 7*(m-7-D n k/m-k-1) ∧ D n k < (m-6)*(m-12) := by
  subst m
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1

theorem result_at (n k m x : Int) (hm : m = n-k) (hv : verified n k = true)
    (hx : 0 ≤ x) (hu : x ≤ m) (hf : (m-x)*x ≤ D n k) :
    (5*m ≤ 8*x ∨ (8*x ≤ 3*m ∧ 0 < profit m k x)) ∧
    ((8*x ≤ 3*m ∨ m-7 ≤ x) ∨ E n < (m-x)*(x-2*k-2)) := by
  subst m
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2 x (belongs hx hu)
  unfold test at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (Int.not_lt.mpr hf)

theorem gap (n k m x : Int) (hm : m = n-k) (hv : verified n k = true)
    (hx : 0 ≤ x) (hu : x ≤ m) (hf : (m-x)*x ≤ D n k)
    (hg : (m-x)*(x-2*k-2) ≤ E n) : 8*x ≤ 3*m ∨ m-7 ≤ x := by
  exact (result_at n k m x hm hv hx hu hf).2.resolve_right (Int.not_lt.mpr hg)

theorem outliers (n k m s : Int) (hm : m = n-k) (hv : verified n k = true)
    (hs : s*(m-7-D n k/m-k-1) ≤ E n) :
    s ≤ 6 ∧ D n k < (m-s)*(m-2*s) := by
  obtain ⟨ha,hb,hc,hd⟩ := information n k m hm hv
  have hz : s ≤ 6 := by
    apply Classical.byContradiction
    intro h
    have hp := Int.mul_le_mul_of_nonneg_right (show 7 ≤ s by omega)
      (show 0 ≤ m-7-D n k/m-k-1 by omega)
    omega
  have hp := Int.mul_nonneg (show 0 ≤ 6-s by omega)
    (show 0 ≤ 3*m-2*s-12 by omega)
  have he : (6-s)*(3*m-2*s-12) = (m-s)*(m-2*s)-(m-6)*(m-12) := by grind
  omega

/-- The test for x = r+2s can be used after the test for x = r.
    This eliminates any need for an enumeration of pairs of parameters. -/
theorem holes (n k m s u r : Int) (hk : 0 ≤ k) (hm : m = n-k) (hv : verified n k = true)
    (hu : u = m-s) (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (hmean : 8*(u*r) ≤ (u+r)*(3*m)) (hf : r*(u-r) ≤ D n k-2*s*(u-s)) :
    0 < 2*u*(k+s)-2*(k+s)*(k+s)-6*u+2+r*(u-r)-6*k*r := by
  have ha := (information n k m hm hv).1
  have h₀ : 8*r < 5*m := by
    apply Classical.byContradiction
    intro h
    have h₁ := Int.mul_nonneg (show 0 ≤ 8*r-5*m by omega)
      (show 0 ≤ 8*u-3*m by omega)
    have h₂ := Int.mul_pos (show 0 < m by omega) (show 0 < 16*u-15*m by omega)
    have he : (8*r-5*m)*(8*u-3*m) + m*(16*u-15*m) =
        8*(8*(u*r)-(u+r)*(3*m)) := by grind
    omega
  have h₁ := Int.mul_nonneg hs (show 0 ≤ 2*m-4*s-r by omega)
  have he : (m-r)*r+s*(2*m-4*s-r) = r*(u-r)+2*s*(u-s) := by rw [hu]; grind
  have hr' := (result_at n k m r hm hv hr (by omega) (by omega)).1
  have h₂ := Int.mul_nonneg hs hr
  have hf' : (m-(r+2*s))*(r+2*s)+3*(s*r) = r*(u-r)+2*s*(u-s) := by rw [hu]; grind
  have hp : 0 < profit m k (r+2*s) := by
    have := (result_at n k m (r+2*s) hm hv (by omega) (by omega) (by omega)).1
    omega
  have h₄ := Int.mul_nonneg hs (show 0 ≤ 6*k+6+3*r by omega)
  have hq : 2*u*(k+s)-2*(k+s)*(k+s)-6*u+2+r*(u-r)-6*k*r =
      profit m k (r+2*s)+s*(6*k+6+3*r) := by unfold profit; rw [hu]; grind
  omega

theorem payment_to_D (n k m S b v L failures : Int) (hm : m = n-k)
    (hr : 161 ≤ m) (hS : S ≤ m*k+E n) (hv : 0 ≤ v)
    (hJ : 40*m*k+45*S+360*b+36*v ≤ 45*J8 n)
    (hL : m*(m-1) ≤ L+S) (hM : 15*L ≤ W n m*b+45*v) (hf : failures ≤ m+S) :
    failures ≤ D n k := by
  have hw : 450 ≤ W n m := by unfold W; split <;> omega
  have hx := price_clear _ _ _ _ _ _ _ _ hw hv hJ hL hM
  subst m
  change S ≤ bound n k at hx
  unfold D
  omega

/-- Cauchy estimates and mean-loss approximations are unnecessary in this
    branch. The two last inequalities are the coset count and the global
    tangent estimate on a strictly violating configuration. -/
theorem finite_exclusion (n k m s u r : Int) (hk : 1 ≤ k) (hm : m = n-k)
    (hv : verified n k = true) (hu : u = m-s)
    (hs : 0 ≤ s) (hs' : s*(m-7-D n k/m-k-1) ≤ E n)
    (hr : 0 ≤ r) (hmean : 8*(u*r) ≤ (u+r)*(3*m))
    (hf : r*(u-r) ≤ D n k-2*s*(u-s))
    (bad : 2*u*(k+s)-2*(k+s)*(k+s)-6*u+2+r*(u-r)-6*k*r ≤ 0) : False := by
  have hz := (outliers n k m s hm hv hs').1
  have hp := holes n k m s u r (by omega) hm hv hu hs hz hr hmean hf
  omega

#print axioms OrchardNear.classify
#print axioms OrchardNear.payment_to_D
#print axioms OrchardNear.gap
#print axioms OrchardNear.finite_exclusion
end OrchardNear
