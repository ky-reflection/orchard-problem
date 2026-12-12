import triples.orchard_384

/- Exact polynomial certificate. All integer decisions reduce in the kernel.
   A geometric violation must yield a failed coefficient comparison. -/
namespace OrchardDescent.Ends
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000

structure Band where
  ref : Int
  last : Int
  firstA : Int
  lastA : Int
  l : Int
  r : Int
  price : Int
  top : Int
  reserve : Int

def bands : List Band := [
  ⟨331, 337, 0, 0, 0, 4142, 377, 108, 0⟩,
  ⟨331, 337, 0, 0, 4142, 4416, 411, 108, 0⟩,
  ⟨331, 337, 0, 0, 4416, 4623, 429, 108, 0⟩,
  ⟨331, 337, 0, 0, 4623, 4754, 446, 108, 0⟩,
  ⟨331, 337, 0, 0, 4754, 4847, 458, 108, 0⟩,
  ⟨331, 337, 0, 0, 4847, 4924, 468, 108, 0⟩,
  ⟨331, 337, 0, 0, 4924, 4979, 476, 108, 0⟩,
  ⟨331, 337, 0, 0, 4979, 5030, 482, 108, 0⟩,
  ⟨331, 337, 0, 0, 5030, 5070, 487, 108, 0⟩,
  ⟨331, 337, 0, 0, 5070, 5097, 490, 108, 0⟩,
  ⟨331, 337, 0, 0, 5097, 5128, 493, 108, 0⟩,
  ⟨331, 337, 0, 0, 5128, 5179, 497, 108, 0⟩,
  ⟨331, 337, 0, 0, 5179, 5313, 504, 108, 0⟩,
  ⟨331, 337, 0, 0, 5313, 5456, 522, 108, 0⟩,
  ⟨331, 337, 0, 0, 5456, 5508, 543, 108, 0⟩,
  ⟨331, 337, 109, 112, 0, 4302, 398, 91, 7310⟩,
  ⟨331, 337, 109, 112, 4302, 4604, 425, 91, 7057⟩,
  ⟨331, 337, 109, 112, 4604, 4762, 445, 91, 6870⟩,
  ⟨331, 337, 109, 112, 4762, 4867, 458, 91, 6748⟩,
  ⟨331, 337, 109, 112, 4867, 4948, 466, 91, 6673⟩,
  ⟨331, 337, 109, 112, 4948, 5070, 473, 91, 6608⟩,
  ⟨331, 337, 109, 112, 5070, 5190, 488, 91, 6467⟩,
  ⟨331, 337, 109, 112, 5190, 5239, 503, 91, 6327⟩,
  ⟨331, 337, 113, 116, 0, 4369, 406, 84, 7955⟩,
  ⟨331, 337, 113, 116, 4369, 4642, 430, 84, 7722⟩,
  ⟨331, 337, 113, 116, 4642, 4775, 447, 84, 7557⟩,
  ⟨331, 337, 113, 116, 4775, 4860, 457, 84, 7460⟩,
  ⟨331, 337, 113, 116, 4860, 4916, 463, 84, 7402⟩,
  ⟨331, 337, 113, 116, 4916, 5040, 469, 84, 7343⟩,
  ⟨331, 337, 113, 116, 5040, 5150, 483, 84, 7208⟩,
  ⟨331, 337, 113, 116, 5150, 5208, 498, 84, 7062⟩,
  ⟨331, 337, 117, 120, 0, 4430, 412, 77, 8647⟩,
  ⟨331, 337, 117, 120, 4430, 4658, 432, 77, 8446⟩,
  ⟨331, 337, 117, 120, 4658, 4772, 447, 77, 8295⟩,
  ⟨331, 337, 117, 120, 4772, 4842, 455, 77, 8214⟩,
  ⟨331, 337, 117, 120, 4842, 4880, 460, 77, 8164⟩,
  ⟨331, 337, 117, 120, 4880, 4993, 464, 77, 8124⟩,
  ⟨331, 337, 117, 120, 4993, 5095, 476, 77, 8003⟩,
  ⟨331, 337, 117, 120, 5095, 5176, 490, 77, 7863⟩,
  ⟨331, 337, 121, 123, 0, 4579, 422, 71, 9127⟩,
  ⟨331, 337, 121, 123, 4579, 4751, 443, 71, 8910⟩,
  ⟨331, 337, 121, 123, 4751, 4838, 453, 71, 8807⟩,
  ⟨331, 337, 121, 123, 4838, 4967, 460, 71, 8735⟩,
  ⟨331, 337, 121, 123, 4967, 5078, 474, 71, 8591⟩,
  ⟨331, 337, 121, 123, 5078, 5142, 488, 71, 8447⟩,
  ⟨331, 337, 124, 126, 0, 4599, 424, 67, 9704⟩,
  ⟨331, 337, 124, 126, 4599, 4739, 442, 67, 9514⟩,
  ⟨331, 337, 124, 126, 4739, 4804, 450, 67, 9430⟩,
  ⟨331, 337, 124, 126, 4804, 4865, 455, 67, 9377⟩,
  ⟨331, 337, 124, 126, 4865, 4974, 461, 67, 9314⟩,
  ⟨331, 337, 124, 126, 4974, 5078, 474, 67, 9176⟩,
  ⟨331, 337, 124, 126, 5078, 5117, 485, 67, 9060⟩,
  ⟨331, 337, 127, 128, 0, 4641, 429, 63, 10060⟩,
  ⟨331, 337, 127, 128, 4641, 4769, 444, 63, 9899⟩,
  ⟨331, 337, 127, 128, 4769, 4907, 453, 63, 9802⟩,
  ⟨331, 337, 127, 128, 4907, 5027, 467, 63, 9652⟩,
  ⟨331, 337, 127, 128, 5027, 5091, 482, 63, 9491⟩,
  ⟨331, 337, 129, 130, 0, 4647, 430, 61, 10465⟩,
  ⟨331, 337, 129, 130, 4647, 4757, 443, 61, 10323⟩,
  ⟨331, 337, 129, 130, 4757, 4877, 451, 61, 10236⟩,
  ⟨331, 337, 129, 130, 4877, 4982, 462, 61, 10116⟩,
  ⟨331, 337, 129, 130, 4982, 5074, 475, 61, 9974⟩,
  ⟨331, 337, 131, 132, 0, 4671, 433, 58, 10855⟩,
  ⟨331, 337, 131, 132, 4671, 4753, 443, 58, 10745⟩,
  ⟨331, 337, 131, 132, 4753, 4843, 449, 58, 10678⟩,
  ⟨331, 337, 131, 132, 4843, 4946, 457, 58, 10590⟩,
  ⟨331, 337, 131, 132, 4946, 5047, 470, 58, 10446⟩,
  ⟨331, 337, 131, 132, 5047, 5056, 476, 58, 10379⟩,
  ⟨331, 337, 133, 133, 0, 4728, 438, 56, 11014⟩,
  ⟨331, 337, 133, 133, 4728, 4879, 449, 56, 10892⟩,
  ⟨331, 337, 133, 133, 4879, 4990, 463, 56, 10735⟩,
  ⟨331, 337, 133, 133, 4990, 5038, 475, 56, 10601⟩,
  ⟨331, 337, 134, 134, 0, 4755, 441, 55, 11197⟩,
  ⟨331, 337, 134, 134, 4755, 4894, 451, 55, 11084⟩,
  ⟨331, 337, 134, 134, 4894, 4999, 464, 55, 10938⟩,
  ⟨331, 337, 134, 134, 4999, 5029, 473, 55, 10837⟩,
  ⟨331, 337, 135, 135, 0, 4754, 441, 54, 11415⟩,
  ⟨331, 337, 135, 135, 4754, 4879, 449, 54, 11324⟩,
  ⟨331, 337, 135, 135, 4879, 4982, 462, 54, 11177⟩,
  ⟨331, 337, 135, 135, 4982, 5020, 472, 54, 11064⟩,
  ⟨338, 350, 0, 0, 0, 4281, 394, 108, 0⟩,
  ⟨338, 350, 0, 0, 4281, 4672, 433, 108, 0⟩,
  ⟨338, 350, 0, 0, 4672, 4906, 462, 108, 0⟩,
  ⟨338, 350, 0, 0, 4906, 5090, 484, 108, 0⟩,
  ⟨338, 350, 0, 0, 5090, 5318, 504, 108, 0⟩,
  ⟨338, 350, 0, 0, 5318, 5532, 531, 108, 0⟩,
  ⟨338, 350, 0, 0, 5532, 5613, 558, 108, 0⟩,
  ⟨338, 350, 109, 119, 0, 4374, 406, 91, 8516⟩,
  ⟨338, 350, 109, 119, 4374, 4668, 433, 91, 8247⟩,
  ⟨338, 350, 109, 119, 4668, 4814, 452, 91, 8058⟩,
  ⟨338, 350, 109, 119, 4814, 4912, 464, 91, 7938⟩,
  ⟨338, 350, 109, 119, 4912, 4971, 471, 91, 7868⟩,
  ⟨338, 350, 109, 119, 4971, 4997, 476, 91, 7818⟩,
  ⟨338, 350, 109, 119, 4997, 5126, 479, 91, 7789⟩,
  ⟨338, 350, 109, 119, 5126, 5239, 494, 91, 7639⟩,
  ⟨338, 350, 109, 119, 5239, 5361, 510, 91, 7480⟩,
  ⟨338, 350, 120, 128, 0, 4664, 432, 71, 10027⟩,
  ⟨338, 350, 120, 128, 4664, 4832, 453, 71, 9802⟩,
  ⟨338, 350, 120, 128, 4832, 4928, 463, 71, 9695⟩,
  ⟨338, 350, 120, 128, 4928, 5059, 471, 71, 9609⟩,
  ⟨338, 350, 120, 128, 5059, 5178, 486, 71, 9448⟩,
  ⟨338, 350, 120, 128, 5178, 5276, 499, 71, 9308⟩,
  ⟨338, 350, 129, 135, 0, 4780, 445, 59, 11370⟩,
  ⟨338, 350, 129, 135, 4780, 4916, 457, 59, 11234⟩,
  ⟨338, 350, 129, 135, 4916, 5045, 469, 59, 11098⟩,
  ⟨338, 350, 129, 135, 5045, 5162, 484, 59, 10928⟩,
  ⟨338, 350, 129, 135, 5162, 5202, 489, 59, 10871⟩,
  ⟨351, 360, 0, 0, 0, 4646, 427, 108, 0⟩,
  ⟨351, 360, 0, 0, 4646, 5101, 481, 108, 0⟩,
  ⟨351, 360, 0, 0, 5101, 5473, 522, 108, 0⟩,
  ⟨351, 360, 0, 0, 5473, 5693, 566, 108, 0⟩,
  ⟨351, 360, 109, 131, 0, 4581, 422, 90, 10764⟩,
  ⟨351, 360, 109, 131, 4581, 4826, 453, 90, 10423⟩,
  ⟨351, 360, 109, 131, 4826, 4959, 470, 90, 10236⟩,
  ⟨351, 360, 109, 131, 4959, 5026, 480, 90, 10126⟩,
  ⟨351, 360, 109, 131, 5026, 5072, 485, 90, 10071⟩,
  ⟨351, 360, 109, 131, 5072, 5114, 489, 90, 10027⟩,
  ⟨351, 360, 109, 131, 5114, 5248, 494, 90, 9972⟩,
  ⟨351, 360, 109, 131, 5248, 5376, 510, 90, 9797⟩,
  ⟨351, 360, 109, 131, 5376, 5453, 527, 90, 9610⟩,
  ⟨351, 360, 132, 135, 0, 5273, 521, 53, 10508⟩,
  ⟨361, 370, 0, 0, 0, 4864, 452, 108, 0⟩,
  ⟨361, 370, 0, 0, 4864, 5430, 516, 108, 0⟩,
  ⟨361, 370, 0, 0, 5430, 5771, 572, 108, 0⟩,
  ⟨361, 370, 109, 135, 0, 4759, 442, 90, 11404⟩,
  ⟨361, 370, 109, 135, 4759, 5063, 478, 90, 10996⟩,
  ⟨361, 370, 109, 135, 5063, 5312, 501, 90, 10735⟩,
  ⟨361, 370, 109, 135, 5312, 5517, 527, 90, 10440⟩,
  ⟨361, 370, 109, 135, 5517, 5543, 546, 90, 10225⟩,
  ⟨371, 383, 0, 0, 0, 5089, 477, 108, 0⟩,
  ⟨371, 383, 0, 0, 5089, 5714, 551, 108, 0⟩,
  ⟨371, 383, 0, 0, 5714, 5872, 600, 108, 0⟩,
  ⟨371, 383, 109, 135, 0, 5027, 471, 89, 11075⟩,
  ⟨371, 383, 109, 135, 5027, 5444, 517, 89, 10554⟩,
  ⟨371, 383, 109, 135, 5444, 5657, 557, 89, 10100⟩]

def sizes := (List.range 66).map (fun (i : Nat) => (i : Int) + 43)

def factor (b : Band) : Int := if b.firstA = 0 then 1 else b.firstA*(b.firstA-9)
-- Width j and remaining part j' give the actual coefficient 9 j'/j.
def width (b : Band) : Int := max 1 b.firstA
def part (b : Band) : Int := max 1 (b.firstA-9)
def arg (b : Band) (t : Int) : Int :=
  if b.firstA = 0 then t else (t-900)*b.firstA

-- 400 times demand after removing a possible largest cubic.
def need (b : Band) (n : Int) : Int :=
  400*(n*n-80*n+550-b.reserve) - 10*b.price*(19*n-142)

def deriv (b : Band) : Int := 800*b.ref - 32000 - 190*b.price

-- 400 times (width/part)*(a-9)*E, represented as a numerator and denominator.
def ratio (b : Band) (a : Int) : Int × Int :=
  let k := 293*a-3350
  let d := k-25*b.price
  let cap := a*a-3*a-48
  let m := (if a < 55 then 570 else if a ≤ 65 then 585 else 600)*a
  let h := if a < 55 then 1250 else 1500
  let w := k+3000-h
  let z := if 49 ≤ a ∧ a ≤ 74 then
             if d ≤ h then (d*m,250000)
             else ((d-h)*(250000*cap-h*m)+h*m*w,250000*w)
           else (d*cap,k+3000)
  (width b*400*(a-9)*z.1,part b*z.2)

def valley (q u x e l r : Int) : Bool :=
  if q*x ≤ (q+u)*l then decide (0 < q*(x-l)^2-u*(e-l*l))
  else if (q+u)*r ≤ q*x then decide (0 < q*(x-r)^2-u*(e-r*r))
  else decide (e*(q+u) < q*x*x)

def valid (b : Band) (a : Int) : Bool :=
  let (u,v) := ratio b a
  let x := arg b (100*a)
  let q := 9*v*need b b.ref
  let s := 9*v*deriv b
  if b.top < a ∨ u ≤ 0 then true
  else decide (0 < v ∧ 0 < q ∧ 0 < s ∧ arg b b.r < x ∧ 90000*factor b*u ≤ s*(x-arg b b.r)^2)
       && valley q u x (90000*factor b*(b.ref-b.firstA)) (arg b b.l) (arg b b.r)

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
  9*(ratio b a).2*need b n*(arg b (100*a)*c-z)^2 -
    (ratio b a).1*(90000*factor b*(n-b.firstA)*(c*c)-z*z)

private theorem extend (b : Band) (n a z c u v : Int) (hn : b.ref ≤ n)
    (hc : 0 < c) (hr : z ≤ arg b b.r*c) (hv : 0 < v)
    (eq : ratio b a = (u,v))
    (hs : 0 < 9*v*deriv b) (hx : arg b b.r < arg b (100*a))
    (hslope : 90000*factor b*u ≤ 9*v*deriv b*(arg b (100*a)-arg b b.r)^2)
    (h0 : 0 < poly b b.ref a z c) : 0 < poly b n a z c := by
  let s := 9*v*deriv b
  let x := arg b (100*a)
  let r := arg b b.r
  let f := 90000*factor b*u
  change f ≤ s*(x-r)^2 at hslope
  change 0 < s at hs
  change r < x at hx
  change z ≤ r*c at hr
  have h₁ := Int.mul_nonneg (show 0 ≤ s*(x-r)^2-f by omega)
    (Int.le_of_lt (Int.mul_pos hc hc))
  have h₂ := Int.mul_pos (show 0 < x-r by omega) hc
  have hx' : (x-r)*c = x*c-r*c := by grind
  have h₃ := Int.mul_nonneg (show 0 ≤ r*c-z by omega)
    (show 0 ≤ x*c-z+(x-r)*c by omega)
  have h₄ := Int.mul_nonneg (Int.le_of_lt hs) h₃
  have id : s*(x*c-z)^2-f*(c*c) =
      (s*(x-r)^2-f)*(c*c) + s*((r*c-z)*(x*c-z+(x-r)*c)) := by grind
  have h₅ := Int.mul_nonneg (show 0 ≤ n-b.ref by omega)
    (show 0 ≤ s*(x*c-z)^2-f*(c*c) by omega)
  have h₆ := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (show (0:Int)<3600 by omega) hv))
    (sq0 ((n-b.ref)*(x*c-z)))
  have growth : poly b n a z c = poly b b.ref a z c +
      (n-b.ref)*(s*(x*c-z)^2-f*(c*c)) +
      3600*v*(((n-b.ref)*(x*c-z))*((n-b.ref)*(x*c-z))) := by
    unfold poly
    rw [eq]
    unfold x f s deriv need
    grind
  omega

/-- z/c is the scaled argument of a band. The size 330 uses reference 331. -/
def Bad (n : Int) : Prop :=
  ∃ b ∈ bands, ∃ a ∈ sizes, ∃ z c : Int, b.ref ≤ n ∧ a ≤ b.top ∧
    0 < (ratio b a).1 ∧ 0 < c ∧ arg b b.l*c ≤ z ∧ z ≤ arg b b.r*c ∧ poly b n a z c ≤ 0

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
  if n < 384 then Bad (max n 331) else Triples.NumericalCase n

theorem exclude_from_330 (n : Int) (_hn : 330 ≤ n) : ¬ NumericalCase n := by
  unfold NumericalCase
  split
  · exact exclude_band _
  · exact Triples.exclude_from_384 n (by omega)

theorem conditional_upper_330 (n triples : Int) (hn : 330 ≤ n)
    (reduction : n*(n-3)/6 + 1 < triples → NumericalCase n) :
    triples ≤ n*(n-3)/6 + 1 :=
  Int.le_of_not_gt (fun h => exclude_from_330 n hn (reduction h))

end OrchardDescent.Ends
#print axioms OrchardDescent.Ends.exclude_from_330
#print axioms OrchardDescent.Ends.conditional_upper_330
