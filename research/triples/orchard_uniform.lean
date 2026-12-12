import triples.orchard_losses

/- Integer endpoints for the all-smooth and small-complement arguments.
   The hypotheses isolate the coset and the geometric reinsertion step. -/
namespace OrchardLosses
set_option maxHeartbeats 5000000

theorem smooth_gap (m l : Int) (hm : 17 ≤ m) (hd : (m-l)*l ≤ 3*m-8) :
    l ≤ 3 ∨ m-3 ≤ l := by
  apply Classical.byContradiction
  intro h
  have h₁ := Int.mul_nonneg (show 0 ≤ l-4 by omega) (show 0 ≤ m-4-l by omega)
  have h₂ : (l-4)*(m-4-l) = (m-l)*l-4*(m-4) := by grind
  omega

theorem smooth_close (m s : Int) (hm : 17 ≤ m) (hs : s*(m-5) ≤ 3*m-8) :
    s ≤ 3 ∧ 3*m-8 < (m-s)*(m-2*s) := by
  have h : s ≤ 3 := by
    apply Classical.byContradiction
    intro hn
    have h₁ := Int.mul_le_mul_of_nonneg_right (show 4 ≤ s by omega)
      (show 0 ≤ m-5 by omega)
    omega
  have ha := Int.mul_nonneg (show 0 ≤ m-s-14 by omega) (show 0 ≤ m-2*s by omega)
  have he : (m-s-14)*(m-2*s) = (m-s)*(m-2*s) - 14*(m-2*s) := by grind
  omega

theorem smooth_outliers (m s : Int) (hm : 17 ≤ m) (hs : s ≤ 3)
    (hd : 2*s*(m-2*s) ≤ 3*m-8) : s ≤ 1 := by
  apply Classical.byContradiction
  intro h
  have ha := Int.mul_le_mul_of_nonneg_right (show 4 ≤ 2*s by omega)
    (show 0 ≤ m-2*s by omega)
  omega

theorem smooth_holes (m s r : Int) (hm : 17 ≤ m) (hs : s ≤ 1)
    (h : (m-s)*r ≤ (m-s+r)*3) : r ≤ 3 := by
  apply Classical.byContradiction
  intro hn
  have ha := Int.mul_le_mul_of_nonneg_right (show 16 ≤ m-s by omega)
    (show 0 ≤ r-3 by omega)
  have he : (m-s)*(r-3) = (m-s)*r-3*(m-s) := by grind
  omega

theorem smooth_delete (m s r : Int) (hm : 17 ≤ m) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 1 ≤ r) (hr' : r ≤ 3) :
    0 ≤ (2*s+r)*(m-s)+s*s-r*r-3*s-12*r-4 := by
  have a : s = 0 ∨ s = 1 := by omega
  have b : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases a with h|h <;> rcases b with g|g|g <;> subst s <;> subst r <;> omega

/-- This parameter region includes k ≤ 102 from n = 559, and k ≤ 3
    from n = 207. In all applications k counts the singular original too. -/
def Small (m k : Int) : Prop := 204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)

theorem covers_small (n k : Int) (h : (207 ≤ n ∧ k ≤ 3) ∨ (559 ≤ n ∧ k ≤ 102))
    (hk : 1 ≤ k) : Small (n-k) k := by unfold Small; omega

theorem budget_small (m k : Int) (h : Small m k) :
    64*(m*(k+3)+2*k-8) < 15*m*m := by
  unfold Small at h
  have hp := Int.mul_pos (show 0 < m by omega) (show 0 < 15*m-64*(k+4) by omega)
  have he : m*(15*m-64*(k+4)) = 15*m*m-64*(m*(k+3)+2*k-8)-64*(m-2*k+8) := by grind
  omega

theorem gap_small (m k l : Int) (h : Small m k)
    (hf : (m-l)*l ≤ m*(k+3)+2*k-8) (hg : (m-l)*(l-2*k-2) ≤ 2*(m+k-4)) :
    8*l ≤ 3*m ∨ m-15 ≤ l := by
  have hb := budget_small m k h
  unfold Small at h
  apply Classical.byContradiction
  intro nh
  have hc : 5*m < 8*l := by
    apply Classical.byContradiction
    intro he
    have h₁ := Int.mul_nonneg (show 0 ≤ 8*l-3*m by omega)
      (show 0 ≤ 5*m-8*l by omega)
    have h₂ : (8*l-3*m)*(5*m-8*l) = 64*((m-l)*l)-15*m*m := by grind
    omega
  have hp := Int.mul_le_mul_of_nonneg_right (show 16 ≤ m-l by omega)
    (show 0 ≤ l-2*k-2 by omega)
  omega

theorem close_small (m k s : Int) (h : Small m k)
    (hs : s*(m-2*k-19) ≤ 2*(m+k-4)) :
    s ≤ 4 ∧ m*(k+3)+2*k-8 < (m-s)*(m-2*s) := by
  have hb := budget_small m k h
  rw [show 15*m*m = 15*(m*m) by grind] at hb
  unfold Small at h
  have ha : s ≤ 4 := by
    apply Classical.byContradiction
    intro hn
    have h₁ := Int.mul_le_mul_of_nonneg_right (show 5 ≤ s by omega)
      (show 0 ≤ m-2*k-19 by omega)
    omega
  have h₁ := Int.mul_nonneg (show 0 ≤ 2*(m-s)-m by omega)
    (show 0 ≤ 2*(m-2*s)-m by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 2*m-6*s by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m by omega)
  have he : (2*(m-s)-m)*(2*(m-2*s)-m) + m*(2*m-6*s) =
      4*((m-s)*(m-2*s))-m*m := by grind
  omega

/-- The mean over coset translations puts the hole count below 5u/8.
    Then r(u-r) alone excludes the large root. -/
theorem holes_small (m k s u r : Int) (h : Small m k) (hu : u = m-s)
    (hs : 0 ≤ s) (hs' : s ≤ 4) (hr : 0 ≤ r)
    (hmean : 8*(u*r) ≤ (u+r)*(3*m))
    (hf : r*(u-r) ≤ m*(k+3)+2*k-8-2*s*(u-s)) : 8*r ≤ 3*u := by
  unfold Small at h
  have hr' : 8*r < 5*u := by
    apply Classical.byContradiction
    intro hn
    have h₁ := Int.mul_nonneg (show 0 ≤ 8*r-5*u by omega)
      (show 0 ≤ 8*u-3*m by omega)
    have h₂ := Int.mul_pos (show 0 < u by omega) (show 0 < 40*u-39*m by omega)
    have he : (8*r-5*u)*(8*u-3*m) + u*(40*u-39*m) =
        8*(8*(u*r)-(u+r)*(3*m)) := by grind
    omega
  have ha := Int.mul_nonneg hs (show 0 ≤ 2*u-2*s-k-3 by omega)
  have hb := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ 15*u-64*(k+4) by omega)
  have he : u*(k+4)-(m*(k+3)+2*k-8-2*s*(u-s)) =
      u-2*k+8+s*(2*u-2*s-k-3) := by rw [show m=u+s by omega]; grind
  have he' : u*(15*u-64*(k+4)) = 15*u*u-64*(u*(k+4)) := by grind
  apply Classical.byContradiction
  intro hn
  have h₁ := Int.mul_pos (show 0 < 8*r-3*u by omega) (show 0 < 5*u-8*r by omega)
  have h₂ : (8*r-3*u)*(5*u-8*r) = 64*(r*(u-r))-15*u*u := by grind
  omega

/-- Six times the loss after deleting r holes and inserting k external and
    s smooth outlying points. Use the polar bound of six tangents. -/
theorem reinsert_small (u k s r : Int) (hu : 200 ≤ u) (hk : 1 ≤ k)
    (hk' : 4*(k+4) ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 4)
    (hr : 0 ≤ r) (hr' : 8*r ≤ 3*u) :
    0 < (2*(k+s)+r)*u-2*(k+s)*(k+s)-r*r-6*k*r-36*k-12*r-4 := by
  have ha := Int.mul_nonneg hs (show 0 ≤ u-2*k-s by omega)
  have he : (2*(k+s)+r)*u-2*(k+s)*(k+s)-r*r-6*k*r-36*k-12*r-4 =
      2*(s*(u-2*k-s))+(2*k*(u-k-18)-4 + r*(u-r-6*k-12)) := by grind
  by_cases h : 0 ≤ u-r-6*k-12
  · have hb := Int.mul_nonneg hr h
    have hc := Int.mul_le_mul_of_nonneg_right (show 2 ≤ 2*k by omega)
      (show 0 ≤ u-k-18 by omega)
    omega
  · have hb := Int.mul_nonneg (show 0 ≤ 3*u-8*r by omega)
      (show 0 ≤ 8*r+48*k+96-5*u by omega)
    have hc := Int.mul_nonneg (show 0 ≤ u-4*k-16 by omega)
      (show 0 ≤ 12*u+32*k+448 by omega)
    have hd := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ 3*u-544 by omega)
    have hz : 64*(2*k*(u-k-18)-4 + r*(u-r-6*k-12)) =
        (3*u-8*r)*(8*r+48*k+96-5*u) + (u-4*k-16)*(12*u+32*k+448) +
        u*(3*u-544)+6912 := by grind
    omega

theorem exclude_small (m k s u r : Int) (h : Small m k) (hu : u = m-s)
    (hs : 0 ≤ s) (hs' : s*(m-2*k-19) ≤ 2*(m+k-4)) (hr : 0 ≤ r)
    (hmean : 8*(u*r) ≤ (u+r)*(3*m))
    (hf : r*(u-r) ≤ m*(k+3)+2*k-8-2*s*(u-s))
    (hv : (2*(k+s)+r)*u-2*(k+s)*(k+s)-r*r-6*k*r-36*k-12*r-4 ≤ 0) : False := by
  have h₁ := (close_small m k s h hs').1
  have h₂ := holes_small m k s u r h hu hs h₁ hr hmean hf
  unfold Small at h
  have h₃ := reinsert_small u k s r (by omega) (by omega) (by omega) hs h₁ hr h₂
  omega

#print axioms OrchardLosses.smooth_gap
#print axioms OrchardLosses.smooth_close
#print axioms OrchardLosses.smooth_outliers
#print axioms OrchardLosses.smooth_holes
#print axioms OrchardLosses.smooth_delete
#print axioms OrchardLosses.covers_small
#print axioms OrchardLosses.gap_small
#print axioms OrchardLosses.exclude_small
end OrchardLosses
