import orchard_descent

/- Arithmetic of the whole-triple descent. No native_decide or imported
   arithmetic results below 574. The geometric input is a witness in Bad. -/
namespace OrchardDescent.Triples
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

structure Band where
  ref : Int
  l : Int
  r : Int
  price : Int
  top : Int
  rebate : Int

def bands : List Band := [
  ⟨385, 0, 4300, 440, 108, 0⟩,
  ⟨385, 0, 4300, 440, 125, 2500⟩,
  ⟨385, 4300, 4648, 442, 125, 0⟩,
  ⟨385, 4648, 4804, 464, 125, 0⟩,
  ⟨385, 4804, 4908, 475, 125, 0⟩,
  ⟨385, 4908, 5018, 484, 125, 0⟩,
  ⟨385, 5018, 5145, 494, 125, 0⟩,
  ⟨385, 5145, 5238, 506, 125, 0⟩,
  ⟨385, 5238, 5308, 515, 125, 0⟩,
  ⟨385, 5308, 5370, 523, 125, 0⟩,
  ⟨385, 5370, 5422, 529, 125, 0⟩,
  ⟨385, 5422, 5444, 532, 125, 0⟩,
  ⟨385, 5444, 5461, 534, 125, 0⟩,
  ⟨385, 5461, 5478, 536, 125, 0⟩,
  ⟨385, 5478, 5488, 537, 125, 0⟩,
  ⟨385, 5488, 5497, 538, 125, 0⟩,
  ⟨385, 5497, 5507, 539, 125, 0⟩,
  ⟨385, 5507, 5529, 541, 125, 0⟩,
  ⟨385, 5529, 5550, 543, 125, 0⟩,
  ⟨385, 5550, 5584, 546, 125, 0⟩,
  ⟨385, 5584, 5680, 551, 125, 0⟩,
  ⟨385, 5680, 5817, 564, 125, 0⟩,
  ⟨385, 5817, 5974, 584, 125, 0⟩,
  ⟨385, 5974, 6000, 595, 125, 0⟩,
  ⟨401, 0, 4707, 444, 125, 0⟩,
  ⟨401, 4707, 5203, 496, 125, 0⟩,
  ⟨401, 5203, 5544, 535, 125, 0⟩,
  ⟨401, 5544, 5878, 570, 125, 0⟩,
  ⟨401, 5878, 6184, 609, 125, 0⟩,
  ⟨401, 6184, 6200, 628, 125, 0⟩,
  ⟨425, 0, 5277, 501, 125, 0⟩,
  ⟨425, 5277, 5954, 578, 125, 0⟩,
  ⟨425, 5954, 6500, 647, 125, 0⟩,
  ⟨469, 0, 6213, 607, 125, 0⟩,
  ⟨469, 6213, 6700, 732, 125, 0⟩,
  ⟨486, 0, 6544, 648, 125, 0⟩,
  ⟨486, 6544, 7200, 791, 125, 0⟩]

def sizes := (List.range 77).map (fun (i : Nat) => (i : Int) + 49)

-- 400 times (H - p B₀ - rebate), with b.price = 20 p
def need (b : Band) (n : Int) : Int :=
  20*demand n - b.price*base n - 400*b.rebate

def deriv (b : Band) : Int := 800*b.ref - 38440 - 199*b.price

-- 400 (a-9) times the per-curve excess after a possible exceptional rebate.
def ratio (b : Band) (a : Int) : Int × Int :=
  let k := 293*a-3350
  let d := k-25*b.price
  let cap := a*a-3*a-60
  let m := (if a ≤ 65 then 585 else 600)*a
  let R := if 95 < a then b.rebate else 0
  let z := if 55 ≤ a ∧ a ≤ 74 then
             if d ≤ 1500 then (d*m, 250000)
             else ((d-1500)*(500*cap-3*m)+3*m*(k+1500),500*(k+1500))
           else (d*cap,k+3000)
  (400*(a-9)*(z.1-R*z.2), z.2)

def valley (q u x e l r : Int) : Bool :=
  if q*x ≤ (q+u)*l then decide (0 < q*(x-l)^2-u*(e-l*l))
  else if (q+u)*r ≤ q*x then decide (0 < q*(x-r)^2-u*(e-r*r))
  else decide (e*(q+u) < q*x*x)

def valid (b : Band) (a : Int) : Bool :=
  let (u,v) := ratio b a
  let x := 100*a
  let q := 9*v*need b b.ref
  let s := 9*v*deriv b
  if b.top < a ∨ u ≤ 0 then true
  else decide (0 < v ∧ 0 < q ∧ 0 < s ∧ b.r < x ∧ 90000*u ≤ s*(x-b.r)^2)
       && valley q u x (90000*b.ref) b.l b.r

private theorem checked : bands.all (fun b => sizes.all (valid b)) = true := by
  decide +kernel

#print axioms checked

private theorem sq0 (x : Int) : 0 ≤ x*x := by
  by_cases h : x ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem above (q u x e l r c z : Int) (hq : 0 < q) (hu : 0 < u)
    (hc : 0 < c) (hl : l*c ≤ z) (hr : z ≤ r*c)
    (test : valley q u x e l r = true) :
    0 < q*(x*c-z)^2-u*(e*(c*c)-z*z) := by
  have hcc := Int.mul_pos hc hc
  have hadd : 0 < q+u := by omega
  unfold valley at test
  split at test
  · rename_i side
    have ht := Int.mul_pos (of_decide_eq_true test) hcc
    have h₁ := Int.mul_nonneg (show 0 ≤ z-l*c by omega) (show 0 ≤ z-l*c by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ (q+u)*l-q*x by omega) (Int.le_of_lt hc)
    have h₃ := Int.mul_nonneg (show 0 ≤ z-l*c by omega) h₂
    have h₄ := Int.mul_nonneg (Int.le_of_lt hadd) h₁
    have eq : q*(x*c-z)^2-u*(e*(c*c)-z*z) =
        (q*(x-l)^2-u*(e-l*l))*(c*c) + (q+u)*((z-l*c)*(z-l*c)) +
        2*((z-l*c)*(((q+u)*l-q*x)*c)) := by grind
    omega
  split at test
  · rename_i side
    have ht := Int.mul_pos (of_decide_eq_true test) hcc
    have h₁ := Int.mul_nonneg (show 0 ≤ r*c-z by omega) (show 0 ≤ r*c-z by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ q*x-(q+u)*r by omega) (Int.le_of_lt hc)
    have h₃ := Int.mul_nonneg (show 0 ≤ r*c-z by omega) h₂
    have h₄ := Int.mul_nonneg (Int.le_of_lt hadd) h₁
    have eq : q*(x*c-z)^2-u*(e*(c*c)-z*z) =
        (q*(x-r)^2-u*(e-r*r))*(c*c) + (q+u)*((r*c-z)*(r*c-z)) +
        2*((r*c-z)*((q*x-(q+u)*r)*c)) := by grind
    omega
  have hv := of_decide_eq_true test
  have hp := Int.mul_pos (Int.mul_pos hu (show 0 < q*x*x-e*(q+u) by omega)) hcc
  have hs := sq0 ((q+u)*z-q*x*c)
  have eq : (q+u)*(q*(x*c-z)^2-u*(e*(c*c)-z*z)) =
      ((q+u)*z-q*x*c)*((q+u)*z-q*x*c) + u*(q*x*x-e*(q+u))*(c*c) := by grind
  apply Classical.byContradiction
  intro hh
  have h := Int.le_of_not_gt hh
  have := Int.mul_nonneg (Int.le_of_lt hadd)
    (show 0 ≤ -(q*(x*c-z)^2-u*(e*(c*c)-z*z)) by omega)
  rw [Int.mul_neg] at this
  omega

def poly (b : Band) (n a z c : Int) : Int :=
  9*(ratio b a).2*need b n*(100*a*c-z)^2 -
    (ratio b a).1*(90000*n*(c*c)-z*z)

private theorem extend (b : Band) (n a z c u v : Int) (hn : b.ref ≤ n)
    (hc : 0 < c) (hr : z ≤ b.r*c) (hv : 0 < v)
    (eq : ratio b a = (u,v))
    (hs : 0 < 9*v*deriv b) (hx : b.r < 100*a)
    (hslope : 90000*u ≤ 9*v*deriv b*(100*a-b.r)^2)
    (h0 : 0 < poly b b.ref a z c) : 0 < poly b n a z c := by
  let s := 9*v*deriv b
  have h₁ := Int.mul_nonneg (show 0 ≤ s*(100*a-b.r)^2-90000*u by unfold s; omega)
    (Int.le_of_lt (Int.mul_pos hc hc))
  have h₂ := Int.mul_pos (show 0 < 100*a-b.r by omega) hc
  have hx' : (100*a-b.r)*c = 100*a*c-b.r*c := by grind
  have h₃ := Int.mul_nonneg (show 0 ≤ b.r*c-z by omega)
    (show 0 ≤ 100*a*c-z+(100*a-b.r)*c by omega)
  have h₄ := Int.mul_nonneg (Int.le_of_lt hs) h₃
  have id : s*(100*a*c-z)^2-90000*u*(c*c) =
      (s*(100*a-b.r)^2-90000*u)*(c*c) +
      s*((b.r*c-z)*(100*a*c-z+(100*a-b.r)*c)) := by grind
  have h₅ := Int.mul_nonneg (show 0 ≤ n-b.ref by omega)
    (show 0 ≤ s*(100*a*c-z)^2-90000*u*(c*c) by change 0 < s at hs; unfold s at *; omega)
  have h₆ := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (show (0:Int)<3600 by omega) hv))
    (sq0 ((n-b.ref)*(100*a*c-z)))
  have growth : poly b n a z c = poly b b.ref a z c +
      (n-b.ref)*(s*(100*a*c-z)^2-90000*u*(c*c)) +
      3600*v*(((n-b.ref)*(100*a*c-z))*((n-b.ref)*(100*a*c-z))) := by
    unfold poly
    rw [eq]
    unfold s deriv need demand base
    grind
  omega

/-- t=z/(100c), and n=385 is also used for the size 384. -/
def Bad (n : Int) : Prop :=
  ∃ b ∈ bands, ∃ a ∈ sizes, ∃ z c : Int, b.ref ≤ n ∧ a ≤ b.top ∧
    0 < (ratio b a).1 ∧ 0 < c ∧ b.l*c ≤ z ∧ z ≤ b.r*c ∧ poly b n a z c ≤ 0

theorem exclude_band (n : Int) : ¬ Bad n := by
  rintro ⟨b,hb,a,ha,z,c,hn,ht,hp,hc,hl,hr,hq⟩
  have hv : valid b a = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked b hb) a ha
  obtain ⟨u,v,eq⟩ : ∃ u v : Int, ratio b a = (u,v) :=
    ⟨(ratio b a).1,(ratio b a).2,rfl⟩
  rw [eq] at hp
  change 0 < u at hp
  unfold valid at hv
  rw [eq] at hv
  simp only [show ¬b.top < a by omega, show ¬u ≤ 0 by omega, or_self, ite_false,
    Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hw⟩ := hv
  have h0 : 0 < poly b b.ref a z c := by
    unfold poly
    rw [eq]
    exact above _ _ _ _ _ _ _ _ h₂ hp hc hl hr hw
  exact (Int.not_le_of_gt (extend b n a z c u v hn hc hr h₁ eq h₃ h₄ h₅ h0)) hq

def NumericalCase (n : Int) : Prop :=
  if n < 574 then Bad (max n 385) else Obstruction n

theorem exclude_from_384 (n : Int) (_hn : 384 ≤ n) : ¬ NumericalCase n := by
  unfold NumericalCase
  split
  · exact exclude_band _
  · exact no_obstruction n (by omega)

theorem conditional_upper_384 (n triples : Int) (hn : 384 ≤ n)
    (reduction : n*(n-3)/6 + 1 < triples → NumericalCase n) :
    triples ≤ n*(n-3)/6 + 1 :=
  Int.le_of_not_gt (fun h => exclude_from_384 n hn (reduction h))

end OrchardDescent.Triples
#print axioms OrchardDescent.Triples.exclude_from_384
#print axioms OrchardDescent.Triples.conditional_upper_384
