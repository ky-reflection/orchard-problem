import Std

/-!
Integer arithmetic for the strip moment descent. See docs/descent/README.md.
The input is the numerical obstruction extracted from a putative violation.
No claim about incidences of real points is built into the definitions.
All polynomial identities are proved in Lean. No native evaluation is needed.
-/

namespace OrchardDescent

set_option maxHeartbeats 2000000

-- Twenty times the reference strip count and the residual demand.
def base (n : Int) := 199*n - 1516
def demand (n : Int) := 20*(n*n) - 1922*n + 13368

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

/-- Cleared quadratic at y = 20 M and z = 20 I. -/
def shifted (n y z : Int) : Int :=
  (6*y+17*z)^2 - n*(144*z*z+109440*y-2750400*z)

private theorem shifted_centre (n : Int) (hn : 574 ≤ n) :
    0 < shifted n (demand n) (base n) := by
  have eq : shifted n (demand n) (base n) =
      1423241237700 + (n-574)*(2214048664500 + (n-574)*(12434042425 + (n-574)*(23215296 + (n-574)*(14400)))) := by
    unfold shifted demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-574 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem shifted_left (n : Int) (hn : 574 ≤ n) :
    0 < shifted n (demand n + 40*((60*n)-base n)) (60*n) := by
  have eq : shifted n (demand n + 40*((60*n)-base n)) (60*n) =
      26523413510400 + (n-574)*(1224322191360 + (n-574)*(8688685824 + (n-574)*(19825920 + (n-574)*(14400)))) := by
    unfold shifted demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-574 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem shifted_floor (n : Int) (hn : 574 ≤ n) :
    0 < (demand n + 40*((60*n)-base n)) - 4040*n := by
  have eq : (demand n + 40*((60*n)-base n)) - 4040*n =
      49900 + (n-574)*(11438 + (n-574)*(20)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-574 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem shifted_slope (n : Int) (hn : 574 ≤ n) :
    0 < (2*(329)*(6*demand n+17*base n)-n*(288*base n+2940480)) := by
  have eq : (2*(329)*(6*demand n+17*base n)-n*(288*base n+2940480)) =
      2653280700 + (n-574)*(16985990 + (n-574)*(21648)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-574 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem shifted_positive (n z : Int) (hn : 574 ≤ n) (hu : n ≤ 647)
    (hz : (60*n) ≤ z) :
    0 < shifted n (demand n + (if z ≤ base n then 40 else 52)*(z-base n)) z := by
  have hc := shifted_centre n hn
  split
  · rename_i hzb
    apply left_arc (60*n) (base n) z (66049-144*n) ((2*(257)*(6*demand n+17*base n)-n*(288*base n+1627200)) + (66049-144*n)*(z-base n))
      _ _ _ hz hzb (by omega) _ _ (shifted_left n hn) hc
    · unfold shifted
      grind
    · unfold shifted
      grind
  · rename_i hzb
    apply right_arc (base n) z (108241-144*n) (2*(329)*(6*demand n+17*base n)-n*(288*base n+2940480)) _ _ (by omega) (by omega)
      (Int.le_of_lt (shifted_slope n hn)) _ hc
    unfold shifted
    grind

theorem shifted_exclusion (n y z : Int) (hn : 574 ≤ n) (hu : n ≤ 647)
    (hz : 0 ≤ z) (hcap : 3*y ≤ 202*z)
    (hy : demand n + (if z ≤ base n then 40 else 52)*(z-base n) ≤ y)
    (hq : shifted n y z ≤ 0) : False := by
  have hb : (60*n) ≤ base n := by unfold base; omega
  have hf := shifted_floor n hn
  let u := demand n + (if z ≤ base n then 40 else 52)*(z-base n)
  have hl : (60*n) ≤ z := by
    apply Classical.byContradiction; intro h; rw [ite_eq_left (show z ≤ base n by omega)] at hy; omega
  have hu' : 4040*n < u := by unfold u; split <;> omega
  have hp : 0 < shifted n u z := shifted_positive n z hn hu hl
  have hd : 0 ≤ y-u := by change u ≤ y at hy; omega
  have prod := Int.mul_nonneg hd
    (show 0 ≤ 36*(y+u)+204*z-109440*n by omega)
  have eq : shifted n y z = shifted n u z + (y-u)*(36*(y+u)+204*z-109440*n) := by
    unfold shifted
    grind
  omega

/-- Cleared quadratic at y = 20 M and z = 20 I. -/
def basic (n y z : Int) : Int :=
  y^2 - n*(4*z*z+1980*y)

private theorem basic_centre (n : Int) (hn : 648 ≤ n) :
    0 < basic n (demand n) (base n) := by
  have eq : basic n (demand n) (base n) =
      63277791552 + (n-648)*(102535140992 + (n-648)*(483842940 + (n-648)*(761916 + (n-648)*(400)))) := by
    unfold basic demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-648 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem basic_left (n : Int) (hn : 648 ≤ n) :
    0 < basic n (demand n + 46*(0-base n)) 0 := by
  have eq : basic n (demand n + 46*(0-base n)) 0 =
      27247046656 + (n-648)*(17084012928 + (n-648)*(217449856 + (n-648)*(554160 + (n-648)*(400)))) := by
    unfold basic demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-648 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem basic_floor (n : Int) (hn : 648 ≤ n) :
    0 < (demand n + 46*(0-base n)) - 1980*n := by
  have eq : (demand n + 46*(0-base n)) - 1980*n =
      20896 + (n-648)*(12864 + (n-648)*(20)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-648 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem basic_slope (n : Int) (hn : 648 ≤ n) :
    0 < (2*(58)*(1*demand n+0*base n)-n*(8*base n+114840)) := by
  have eq : (2*(58)*(1*demand n+0*base n)-n*(8*base n+114840)) =
      96210528 + (n-648)*(617824 + (n-648)*(728)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-648 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

private theorem basic_positive (n z : Int) (hn : 648 ≤ n) (hu : n ≤ 810)
    (hz : 0 ≤ z) :
    0 < basic n (demand n + (if z ≤ base n then 46 else 58)*(z-base n)) z := by
  have hc := basic_centre n hn
  split
  · rename_i hzb
    apply left_arc 0 (base n) z (2116-4*n) ((2*(46)*(1*demand n+0*base n)-n*(8*base n+91080)) + (2116-4*n)*(z-base n))
      _ _ _ hz hzb (by omega) _ _ (basic_left n hn) hc
    · unfold basic
      grind
    · unfold basic
      grind
  · rename_i hzb
    apply right_arc (base n) z (3364-4*n) (2*(58)*(1*demand n+0*base n)-n*(8*base n+114840)) _ _ (by omega) (by omega)
      (Int.le_of_lt (basic_slope n hn)) _ hc
    unfold basic
    grind

theorem basic_exclusion (n y z : Int) (hn : 648 ≤ n) (hu : n ≤ 810)
    (hz : 0 ≤ z)
    (hy : demand n + (if z ≤ base n then 46 else 58)*(z-base n) ≤ y)
    (hq : basic n y z ≤ 0) : False := by
  have hb : 0 ≤ base n := by unfold base; omega
  have hf := basic_floor n hn
  let u := demand n + (if z ≤ base n then 46 else 58)*(z-base n)
  have hl : 0 ≤ z := by
    exact hz
  have hu' : 1980*n < u := by unfold u; split <;> omega
  have hp : 0 < basic n u z := basic_positive n z hn hu hl
  have hd : 0 ≤ y-u := by change u ≤ y at hy; omega
  have prod := Int.mul_nonneg hd
    (show 0 ≤ 1*(y+u)+0*z-1980*n by omega)
  have eq : basic n y z = basic n u z + (y-u)*(1*(y+u)+0*z-1980*n) := by
    unfold basic
    grind
  omega

/-- Cleared incidence form. Here y = 20 M and w = 120 c W, c > 0. -/
def moment (n y w c : Int) : Int :=
  (24*y*c + 17*w)^2 - n*(144*w*w + 1751040*y*c*c - 11001600*w*c)

private theorem small_weight (n y c : Int) (hn : 574 ≤ n) (hu : n ≤ 647)
    (hy : 4040*n ≤ y) (hc : 0 < c) : 0 < moment n y (240*n*c) c := by
  have hs := Int.mul_nonneg (show 0 ≤ y-4040*n by omega)
    (show 0 ≤ 576*y + 771840*n by omega)
  have hp := Int.mul_pos (show 0 < n*n from Int.mul_pos (by omega) (by omega))
    (show 0 < 10209081600 - 8294400*n - 1751040*4040 + 11001600*240 by omega)
  have eq : moment n y (240*n*c) c =
      ((y-4040*n)*(576*y+771840*n) +
       n*n*(10209081600 - 8294400*n - 1751040*4040 + 11001600*240))*(c*c) := by
    unfold moment
    grind
  rw [eq]
  exact Int.mul_pos (by omega) (Int.mul_pos hc hc)

theorem weighted_exclusion (n y z w c : Int) (hn : 574 ≤ n) (hu : n ≤ 647)
    (hz : 0 ≤ z) (hc : 0 < c) (hw : 6*y*c ≤ 101*w) (hi : w ≤ 4*z*c)
    (hy : demand n + (if z ≤ base n then 40 else 52)*(z-base n) ≤ y)
    (hq : moment n y w c ≤ 0) : False := by
  have hcap : 3*y ≤ 202*z := by
    apply Classical.byContradiction
    intro h
    have hpos := Int.mul_pos (show 0 < 6*y-404*z by omega) hc
    have eq : (6*y-404*z)*c = 6*y*c - 404*z*c := by grind
    have eq' : 404*z*c = 101*(4*z*c) := by grind
    omega
  have hb : 60*n ≤ base n := by unfold base; omega
  have hf := shifted_floor n hn
  have hy' : 4040*n ≤ y := by split at hy <;> omega
  have hl : 240*n*c ≤ w := by
    have hp := Int.mul_nonneg (show 0 ≤ y-4040*n by omega) (show 0 ≤ c by omega)
    have eq : 6*y*c = 6*((y-4040*n)*c) + 101*(240*n*c) := by grind
    omega
  have pr : 0 < shifted n y z := by
    apply Int.lt_of_not_ge
    exact shifted_exclusion n y z hn hu hz hcap hy
  have ph : 0 < moment n y (4*z*c) c := by
    have eq : moment n y (4*z*c) c = (16*shifted n y z)*(c*c) := by
      unfold moment shifted
      grind
    rw [eq]
    exact Int.mul_pos (by omega) (Int.mul_pos hc hc)
  have pl := small_weight n y c hn hu hy' hc
  have p := left_arc (240*n*c) (4*z*c) w (289-144*n)
    ((289-144*n)*(w+4*z*c)+816*y*c+11001600*n*c)
    (moment n y w c) _ _ hl hi (by omega)
    (by unfold moment; grind) (by unfold moment; grind) pl ph
  omega

private theorem tail (n : Int) (hn : 811 ≤ n) :
    0 < demand n - 72*base n := by
  have eq : demand n - 72*base n =
      98190 + (n-811)*(16190 + (n-811)*(20)) := by
    unfold demand base
    grind
  rw [eq]
  have hx : 0 ≤ n-811 := by omega
  apply horner _ _ _ hx (by omega)
  apply horner _ _ _ hx (by omega)
  omega

/-- Inputs from the pair budget, two simultaneous strip prices, and
the count of directions. The last two coefficients bound the excess
on reducible strips. Y and Z include the factor of twenty. -/
def Accounts (n Y Z p a b : Int) : Prop :=
  ∃ t r x B U : Int, 0 ≤ r ∧ 0 ≤ x ∧
    t + 6*r + x ≤ n-4 ∧
    10*B + U ≤ 106*t - 360 + 216*r + 19*x ∧
    30*B + U ≤ 305*t - 1080 + 672*r + 58*x ∧
    20*(n*(n-1)) ≤ Y + p*(20*B-Z) +
      20*(8*B + 3*U - 2*(2*t + 12*r + 2*x) + a*r + b*x)

/-- Combine the two prices at each of the five slopes. -/
theorem charge (n Y Z p a b : Int)
    (rates : ((p = 40 ∨ p = 52) ∧ a = 1696 ∧ b = 372) ∨
      ((p = 46 ∨ p = 58) ∧ a = 1956 ∧ b = 412) ∨
      (p = 72 ∧ a = 1882 ∧ b = 377))
    (h : Accounts n Y Z p a b) :
    demand n + p*(Z-base n) ≤ Y := by
  obtain ⟨t,r,x,B,U,hr,hx,ht,hj,hk,hc⟩ := h
  have eq : n*(n-1) = n*n-n := by grind
  rw [eq] at hc
  unfold demand base
  rcases rates with ⟨hp,rfl,rfl⟩ | ⟨hp,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases hp with rfl | rfl <;> omega
  · rcases hp with rfl | rfl <;> omega
  · omega

/-- Arithmetic consequences required from the geometric argument.
For 574..647 the incidence weights have a common denominator c.
For 648..810 we use the unshifted incidence moment.
For 811..1240 the price of 72 suffices. Above this, use ten times
the partner cap or its squared comparison for a long line. -/
def Obstruction (n : Int) : Prop :=
  if n ≤ 647 then
    ∃ y z w c : Int, 0 ≤ z ∧ 0 < c ∧ 6*y*c ≤ 101*w ∧ w ≤ 4*z*c ∧
      Accounts n y z (if z ≤ base n then 40 else 52) 1696 372 ∧ moment n y w c ≤ 0
  else if n ≤ 810 then
    ∃ y z : Int, 0 ≤ z ∧
      Accounts n y z (if z ≤ base n then 46 else 58) 1956 412 ∧ basic n y z ≤ 0
  else if n ≤ 1240 then Accounts n 0 0 72 1882 377
  else n-1 < 1240 ∨ (n-21)*(n-21) < 800*n

/-- The numerical obstruction is impossible throughout the proposed range. -/
theorem no_obstruction (n : Int) (hn : 574 ≤ n) : ¬ Obstruction n := by
  unfold Obstruction
  split
  · rintro ⟨y,z,w,c,hz,hc,hw,hi,hy,hq⟩
    exact weighted_exclusion n y z w c hn (by omega) hz hc hw hi (charge _ _ _ _ _ _ (by split <;> omega) hy) hq
  split
  · rintro ⟨y,z,hz,hy,hq⟩
    exact basic_exclusion n y z (by omega) (by omega) hz (charge _ _ _ _ _ _ (by split <;> omega) hy) hq
  split
  · intro acc
    have := tail n (by omega)
    have h := charge _ _ _ _ _ _ (by omega) acc
    omega
  · have h := Int.mul_nonneg (show 0 ≤ n-842 by omega) (show 0 ≤ n by omega)
    have eq : (n-21)*(n-21) = (n-842)*n + 800*n + 441 := by grind
    omega

/-- Conditional upper bound. The hypothesis is the manuscript reduction. -/
theorem conditional_upper (n triples : Int) (hn : 574 ≤ n)
    (reduction : n*(n-3)/6 + 1 < triples → Obstruction n) :
    triples ≤ n*(n-3)/6 + 1 := by
  have h := no_obstruction n hn
  exact Int.le_of_not_gt (fun ht => h (reduction ht))

end OrchardDescent

#print axioms OrchardDescent.no_obstruction
#print axioms OrchardDescent.conditional_upper
