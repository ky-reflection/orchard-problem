import orchard_492

/-!
Arithmetic extension for the mesh argument. See mesh-469.md for the geometric inputs.
Integer scales Y = 20 M, Z = 20 I. The rational count 8 W / 5 is represented by
z = 32 c W with an arbitrary positive common denominator c.
-/

namespace OrchardDescent.Mesh

set_option maxHeartbeats 4000000

private theorem horner (x a b : Int) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    0 < a + x*b := by
  have := Int.mul_nonneg hx (show 0 ≤ b by omega)
  omega

private theorem left_arc (l b z a s q ql qb : Int)
    (hl : l ≤ z) (hr : z ≤ b) (ha : a ≤ 0)
    (el : q = ql + (z-l)*(s + a*(l-b))) (er : q = qb + (z-b)*s)
    (pl : 0 < ql) (pr : 0 < qb) : 0 < q := by
  by_cases h : s ≤ 0
  · have := Int.mul_nonneg_of_nonpos_of_nonpos (show z-b ≤ 0 by omega) h
    omega
  · have h₁ := Int.mul_nonneg_of_nonpos_of_nonpos ha (show l-b ≤ 0 by omega)
    have := Int.mul_nonneg (show 0 ≤ z-l by omega) (show 0 ≤ s+a*(l-b) by omega)
    omega

private theorem right_arc (b z a s q qb : Int)
    (hr : b ≤ z) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (er : q = qb + (z-b)*(s+a*(z-b))) (pr : 0 < qb) : 0 < q := by
  have hd : 0 ≤ z-b := by omega
  have hx := Int.mul_nonneg ha hd
  have := Int.mul_nonneg hd (show 0 ≤ s+a*(z-b) by omega)
  omega

def quad (n y z : Int) : Int :=
  64*(y+7*z)^2 - n*(225*z*z+208640*y-3928000*z)

private theorem centre (n : Int) (hn : 469 ≤ n) :
    0 < quad n (demand n) (base n) := by
  have eq : quad n (demand n) (base n) =
      40293182859675 + (n-469)*(2287515790245 + (n-469)*(14816178809 + (n-469)*(33588335 + (n-469)*(25600)))) := by
    unfold quad demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-469 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem left (n : Int) (hn : 469 ≤ n) :
    0 < quad n (demand n + 31*(46*n-base n)) (46*n) := by
  have eq : quad n (demand n + 31*(46*n-base n)) (46*n) =
      1204308058956 + (n-469)*(753303779732 + (n-469)*(8698787716 + (n-469)*(27138620 + (n-469)*(25600)))) := by
    unfold quad demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-469 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem floor_bound (n : Int) (hn : 469 ≤ n) :
    0 < demand n + 31*(46*n-base n) - 2841*n := by
  have eq : demand n + 31*(46*n-base n) - 2841*n =
      1270 + (n-469)*(9254 + (n-469)*(20)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-469 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem derivative (n : Int) (hn : 469 ≤ n) :
    0 < 6784*(demand n + 7*base n)-n*(450*base n+5669440) := by
  have eq : 6784*(demand n + 7*base n)-n*(450*base n+5669440) =
      6143364890 + (n-469)*(34693964 + (n-469)*(46130)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-469 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

def cleared (n y z c : Int) : Int :=
  64*(y+7*z)^2 - n*(225*z*z+208640*y*c-3928000*z*c)

private theorem positive_price (n z c : Int) (hn : 469 ≤ n) (hu : n ≤ 491)
    (hc : 0 < c) (hz : 46*n*c ≤ z) :
    0 < cleared n (demand n*c +
      (if z ≤ base n*c then 31 else 46)*(z-base n*c)) z c := by
  have he : ∀ y t : Int, cleared n (y*c) (t*c) c = quad n y t * (c*c) := by
    intros
    unfold cleared quad
    grind
  have hb : 0 < cleared n (demand n*c) (base n*c) c := by
    rw [he]
    exact Int.mul_pos (centre n hn) (Int.mul_pos hc hc)
  split
  · rename_i h
    have hl : 0 < cleared n (demand n*c+31*(46*n*c-base n*c)) (46*n*c) c := by
      rw [show demand n*c+31*(46*n*c-base n*c) = (demand n+31*(46*n-base n))*c by grind, he]
      exact Int.mul_pos (left n hn) (Int.mul_pos hc hc)
    apply left_arc (46*n*c) (base n*c) z (92416-225*n)
      ((4864*(demand n+7*base n)-n*(450*base n+2539840))*c +
        (92416-225*n)*(z-base n*c)) _ _ _ hz h (by omega) _ _ hl hb
    · unfold cleared
      grind
    · unfold cleared
      grind
  · rename_i h
    apply right_arc (base n*c) z (179776-225*n)
      ((6784*(demand n+7*base n)-n*(450*base n+5669440))*c)
      _ _ (by omega) (by omega) (Int.le_of_lt (Int.mul_pos (derivative n hn) hc)) _ hb
    unfold cleared
    grind

theorem charge_mesh (n Y Z p : Int) (hp : p = 31 ∨ p = 46)
    (h : Accounts n Y Z p 1440 302) :
    demand n + p*(Z-base n) ≤ Y := by
  obtain ⟨t,r,x,B,U,hr,hx,ht,hj,hk,hc⟩ := h
  have eq : n*(n-1) = n*n-n := by grind
  rw [eq] at hc
  unfold demand base
  rcases hp with rfl | rfl <;> omega

theorem exclude (n Y Z z c : Int) (hn : 469 ≤ n) (hu : n ≤ 491)
    (hc : 0 < c) (hw : 4*Y*c ≤ 247*z) (hi : z ≤ Z*c)
    (ha : Accounts n Y Z (if z ≤ base n*c then 31 else 46) 1440 302)
    (hq : cleared n (Y*c) z c ≤ 0) : False := by
  let p : Int := if z ≤ base n*c then 31 else 46
  have hp : p = 31 ∨ p = 46 := by unfold p; split <;> omega
  have hy := charge_mesh n Y Z p hp ha
  have hy' : demand n*c + p*(z-base n*c) ≤ Y*c := by
    have ht := Int.mul_le_mul_of_nonneg_right hy (Int.le_of_lt hc)
    rw [show (demand n+p*(Z-base n))*c = demand n*c+p*(Z*c-base n*c) by grind] at ht
    rcases hp with h | h <;> rw [h] at ht ⊢ <;> omega
  have hf : 2841*n*c < demand n*c+31*(46*n*c-base n*c) := by
    have ht := Int.mul_pos (floor_bound n hn) hc
    rw [show (demand n+31*(46*n-base n)-2841*n)*c =
        demand n*c+31*(46*n*c-base n*c)-2841*n*c by grind] at ht
    omega
  have hbase := Int.mul_le_mul_of_nonneg_right (show 46*n ≤ base n by unfold base; omega)
    (Int.le_of_lt hc)
  have hw' : 4*(Y*c) ≤ 247*z := by rw [show 4*(Y*c) = 4*Y*c by grind]; exact hw
  have hnc := Int.mul_pos (show 0 < n by omega) hc
  have hz : 46*n*c ≤ z := by
    apply Classical.byContradiction
    intro h
    have he : p = 31 := by unfold p; split <;> omega
    rw [he] at hy'
    have eq : 2841*n*c = 2841*(n*c) := by grind
    have eq' : 46*n*c = 46*(n*c) := by grind
    omega
  let u := demand n*c+p*(z-base n*c)
  have hu' : 2841*n*c < u := by unfold u p; split <;> omega
  have hpos : 0 < cleared n u z c := positive_price n z c hn hu hc hz
  change u ≤ Y*c at hy'
  have eq : 2841*n*c = 2841*(n*c) := by grind
  have eq' : 46*n*c = 46*(n*c) := by grind
  have hs := Int.mul_nonneg (show 0 ≤ Y*c-u by omega)
    (show 0 ≤ 64*(Y*c+u)+896*z-208640*(n*c) by omega)
  have id : cleared n (Y*c) z c = cleared n u z c +
      (Y*c-u)*(64*(Y*c+u)+896*z-208640*(n*c)) := by
    unfold cleared
    grind
  omega

/-- The new numerical branch is used below 492. Larger n use the preceding oval arithmetic. -/
def NumericalCase (n : Int) : Prop :=
  if n < 492 then
    ∃ Y Z z c : Int, 0 < c ∧ 4*Y*c ≤ 247*z ∧ z ≤ Z*c ∧
      Accounts n Y Z (if z ≤ base n*c then 31 else 46) 1440 302 ∧
      cleared n (Y*c) z c ≤ 0
  else Oval.NumericalCase n

theorem exclude_from_469 (n : Int) (hn : 469 ≤ n) : ¬ NumericalCase n := by
  unfold NumericalCase
  split
  · rintro ⟨Y,Z,z,c,hc,hw,hi,ha,hq⟩
    exact exclude n Y Z z c hn (by omega) hc hw hi ha hq
  · exact Oval.exclude_from_492 n (by omega)

theorem conditional_upper_469 (n triples : Int) (hn : 469 ≤ n)
    (reduction : n*(n-3)/6 + 1 < triples → NumericalCase n) :
    triples ≤ n*(n-3)/6 + 1 :=
  Int.le_of_not_gt (fun ht => exclude_from_469 n hn (reduction ht))

end OrchardDescent.Mesh

#print axioms OrchardDescent.Mesh.exclude_from_469
#print axioms OrchardDescent.Mesh.conditional_upper_469
