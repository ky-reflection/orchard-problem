import orchard_descent

/-!
Arithmetic extension for the oval argument. See oval-492.md for the geometric inputs.
Integer scales Y = 20 M, Z = 20 I. The rational count 3 W / 2 is represented by
z = 30 c W with an arbitrary positive common denominator c.
-/

namespace OrchardDescent.Oval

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
  (6*y+45*z)^2 - n*(144*z*z+114480*y-2241600*z)

private theorem centre (n : Int) (hn : 492 ≤ n) :
    0 < quad n (demand n) (base n) := by
  have eq : quad n (demand n) (base n) =
      239981166144 + (n-492)*(1351924284720 + (n-492)*(8967560577 + (n-492)*(19728576 + (n-492)*(14400)))) := by
    unfold quad demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-492 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem left (n : Int) (hn : 492 ≤ n) :
    0 < quad n (demand n + 33*(48*n-base n)) (48*n) := by
  have eq : quad n (demand n + 33*(48*n-base n)) (48*n) =
      3784162468608 + (n-492)*(565931432448 + (n-492)*(5665678164 + (n-492)*(16293024 + (n-492)*(14400)))) := by
    unfold quad demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-492 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem floor_bound (n : Int) (hn : 492 ≤ n) :
    0 < demand n + 33*(48*n-base n) - 3000*n := by
  have eq : demand n + 33*(48*n-base n) - 3000*n =
      31416 + (n-492)*(9775 + (n-492)*(20)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-492 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem derivative (n : Int) (hn : 492 ≤ n) :
    0 < 666*(6*demand n + 45*base n)-n*(288*base n+3253440) := by
  have eq : 666*(6*demand n + 45*base n)-n*(288*base n+3253440) =
      3250274832 + (n-492)*(17713158 + (n-492)*(22608)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-492 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

def cleared (n y z c : Int) : Int :=
  (6*y+45*z)^2 - n*(144*z*z+114480*y*c-2241600*z*c)

private theorem positive_price (n z c : Int) (hn : 492 ≤ n) (hu : n ≤ 573)
    (hc : 0 < c) (hz : 48*n*c ≤ z) :
    0 < cleared n (demand n*c +
      (if z ≤ base n*c then 33 else 48)*(z-base n*c)) z c := by
  have he : ∀ y t : Int, cleared n (y*c) (t*c) c = quad n y t * (c*c) := by
    intros
    unfold cleared quad
    grind
  have hb : 0 < cleared n (demand n*c) (base n*c) c := by
    rw [he]
    exact Int.mul_pos (centre n hn) (Int.mul_pos hc hc)
  split
  · rename_i h
    have hl : 0 < cleared n (demand n*c+33*(48*n*c-base n*c)) (48*n*c) c := by
      rw [show demand n*c+33*(48*n*c-base n*c) = (demand n+33*(48*n-base n))*c by grind, he]
      exact Int.mul_pos (left n hn) (Int.mul_pos hc hc)
    apply left_arc (48*n*c) (base n*c) z (59049-144*n)
      ((486*(6*demand n+45*base n)-n*(288*base n+1536240))*c +
        (59049-144*n)*(z-base n*c)) _ _ _ hz h (by omega) _ _ hl hb
    · unfold cleared
      grind
    · unfold cleared
      grind
  · rename_i h
    apply right_arc (base n*c) z (110889-144*n)
      ((666*(6*demand n+45*base n)-n*(288*base n+3253440))*c)
      _ _ (by omega) (by omega) (Int.le_of_lt (Int.mul_pos (derivative n hn) hc)) _ hb
    unfold cleared
    grind

theorem charge_oval (n Y Z p : Int) (hp : p = 33 ∨ p = 48)
    (h : Accounts n Y Z p 1640 333) :
    demand n + p*(Z-base n) ≤ Y := by
  obtain ⟨t,r,x,B,U,hr,hx,ht,hj,hk,hc⟩ := h
  have eq : n*(n-1) = n*n-n := by grind
  rw [eq] at hc
  unfold demand base
  rcases hp with rfl | rfl <;> omega

theorem exclude (n Y Z z c : Int) (hn : 492 ≤ n) (hu : n ≤ 573)
    (hc : 0 < c) (hw : 2*Y*c ≤ 125*z) (hi : z ≤ Z*c)
    (ha : Accounts n Y Z (if z ≤ base n*c then 33 else 48) 1640 333)
    (hq : cleared n (Y*c) z c ≤ 0) : False := by
  let p : Int := if z ≤ base n*c then 33 else 48
  have hp : p = 33 ∨ p = 48 := by unfold p; split <;> omega
  have hy := charge_oval n Y Z p hp ha
  have hy' : demand n*c + p*(z-base n*c) ≤ Y*c := by
    have ht := Int.mul_le_mul_of_nonneg_right hy (Int.le_of_lt hc)
    rw [show (demand n+p*(Z-base n))*c = demand n*c+p*(Z*c-base n*c) by grind] at ht
    rcases hp with h | h <;> rw [h] at ht ⊢ <;> omega
  have hf : 3000*n*c < demand n*c+33*(48*n*c-base n*c) := by
    have ht := Int.mul_pos (floor_bound n hn) hc
    rw [show (demand n+33*(48*n-base n)-3000*n)*c =
        demand n*c+33*(48*n*c-base n*c)-3000*n*c by grind] at ht
    omega
  have hbase := Int.mul_le_mul_of_nonneg_right (show 48*n ≤ base n by unfold base; omega)
    (Int.le_of_lt hc)
  have hw' : 2*(Y*c) ≤ 125*z := by rw [show 2*(Y*c) = 2*Y*c by grind]; exact hw
  have hz : 48*n*c ≤ z := by
    apply Classical.byContradiction
    intro h
    have he : p = 33 := by unfold p; split <;> omega
    rw [he] at hy'
    have eq : 3000*n*c = 3000*(n*c) := by grind
    have eq' : 48*n*c = 48*(n*c) := by grind
    omega
  let u := demand n*c+p*(z-base n*c)
  have hu' : 3000*n*c < u := by unfold u p; split <;> omega
  have hpos : 0 < cleared n u z c := positive_price n z c hn hu hc hz
  change u ≤ Y*c at hy'
  have hnc := Int.mul_pos (show 0 < n by omega) hc
  have eq : 3000*n*c = 3000*(n*c) := by grind
  have eq' : 48*n*c = 48*(n*c) := by grind
  have hs := Int.mul_nonneg (show 0 ≤ Y*c-u by omega)
    (show 0 ≤ 36*(Y*c+u)+540*z-114480*(n*c) by omega)
  have id : cleared n (Y*c) z c = cleared n u z c +
      (Y*c-u)*(36*(Y*c+u)+540*z-114480*(n*c)) := by
    unfold cleared
    grind
  omega

/-- The new numerical branch is used below 574. Larger n use the published arithmetic. -/
def NumericalCase (n : Int) : Prop :=
  if n < 574 then
    ∃ Y Z z c : Int, 0 < c ∧ 2*Y*c ≤ 125*z ∧ z ≤ Z*c ∧
      Accounts n Y Z (if z ≤ base n*c then 33 else 48) 1640 333 ∧
      cleared n (Y*c) z c ≤ 0
  else Obstruction n

theorem exclude_from_492 (n : Int) (hn : 492 ≤ n) : ¬ NumericalCase n := by
  unfold NumericalCase
  split
  · rintro ⟨Y,Z,z,c,hc,hw,hi,ha,hq⟩
    exact exclude n Y Z z c hn (by omega) hc hw hi ha hq
  · exact no_obstruction n (by omega)

theorem conditional_upper_492 (n triples : Int) (hn : 492 ≤ n)
    (reduction : n*(n-3)/6 + 1 < triples → NumericalCase n) :
    triples ≤ n*(n-3)/6 + 1 :=
  Int.le_of_not_gt (fun ht => exclude_from_492 n hn (reduction ht))

end OrchardDescent.Oval

#print axioms OrchardDescent.Oval.exclude_from_492
#print axioms OrchardDescent.Oval.conditional_upper_492
