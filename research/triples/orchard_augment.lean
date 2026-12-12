import triples.orchard_near_proof

/- Restore all holes at once. Melchior's inequality on the augmented
   real configuration turns a triple through a hole into a debit.
   Geometry is represented by explicit counting inequalities. -/
namespace OrchardAugment
open OrchardNear (numbers belongs J8 E price_clear)
open OrchardLosses (Small covers_small)
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

def margin (u l r : Int) : Int :=
  u*l-l*l-9*u-3*l+13+r*(2*u-2*r-3*l-3)

/-- y counts new triples in the original set before filling holes.
    q of these use a chord through a hole. t is the ordinary line count
    after filling the holes. N = u+r. Counts are doubled to avoid floors. -/
theorem augmented (u l r y q t z f D b n ans : Int)
    (hn : n = u+l) (hB : 6*b ≤ u*u-D-3*z+2*f) (hD : r*(u-r) ≤ D)
    (hf : 0 ≤ f) (hz : f ≤ z) (ha : ans ≤ b+y)
    (hnew : 2*y ≤ 2*q+2*(z-f)+l*(l-1))
    (hcharged : 2*t+6*y ≤ 2*(u+r)*(1+l)+l*(l-1))
    (hmel : 3+q ≤ t) :
    margin u l r ≤ 2*(n*(n-3)+2-6*ans) := by
  subst n
  rw [Int.mul_assoc 2 (u+r)] at hcharged
  have eq : 2*((u+l)*(u+l-3)+2-6*ans)-margin u l r =
      12*(b+y-ans)+2*(u*u-D-3*z+2*f-6*b)+2*(D-r*(u-r))+
      3*z-f+3*(t-q-3)+3*((u+r)*(1+l)-t-3*y+q+z-f-y+l*(l-1)) := by
    unfold margin
    grind
  omega

def W (m : Int) : Int := if m ≤ 165 then 9*m+51 else if m ≤ 220 then 9*m+21 else 10*m+120
def price8 (n : Int) : Int :=
  if n ≤ 260 then (766*(n-OrchardNear.bonus n)-5576)/9
  else if n ≤ 263 then 86*(n-OrchardNear.bonus n)-626 else J8 n

/-- The price-nine cover pays 9/8 per covered mixed direction at
    internal pivots. Only nontriple directions lose the eighth. -/
theorem scaled_price (n m k S b v g w J : Int) (hu : n ≤ 260)
    (hprice : 2*J ≤ 191*(n-OrchardNear.bonus n)-1394)
    (hnon : g+2*w ≤ E n) (hw : 0 ≤ w)
    (hcover : 40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    40*m*k+45*S+360*b+36*v ≤ 45*price8 n := by
  unfold price8
  rw [ite_eq_left hu]
  unfold E at hnon
  omega

def bound (n k : Int) : Int :=
  let m := n-k
  ((9*price8 n-8*m*k)*W m-1080*m*(m-1))/(9*(W m-120))
def minimum (n k : Int) := max 0 (k*(n-k-k+1))
def omitted (n k : Int) := min (E n) (bound n k-minimum n k)
def cap (n k : Int) := n-k+min (bound n k) ((n-k)*k+E n)
def M (n k : Int) := if n ≤ 260 then 132-k else 133-k
def rad (n k : Int) := (n-k-5)*M n k / (n-k-5-M n k)
def base (m k : Int) := m*k-k*k-9*m-3*k+13

def scan (n k : Int) : Bool :=
  let m := n-k
  let v := rad n k
  let d := cap n k
  let e := omitted n k
  decide (196 ≤ m ∧ 45 ≤ k ∧ k ≤ 64 ∧ 4*k+4 ≤ n ∧ d < (m-5)*(m-10) ∧
      0 ≤ e ∧ e < 6*(m-8-d/m-k-1) ∧ 0 < v ∧ 0 < base m k ∧
      0 < base m k+v*(2*m-3*k-28-2*v)) &&
    (numbers (M n k+1) (m-9)).all
      (fun x => decide (d < x*(m-x) ∨ e < (x-2*k-2)*(m-x)))

def test (n k : Int) : Bool :=
  let m := n-k
  decide (204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
    decide (bound n k < minimum n k) || scan n k

theorem checked : (numbers 258 266).all (fun n =>
    (numbers 4 (n-161)).all (test n)) = true := by decide +kernel

structure Cover (n k d g : Int) : Prop where
  count : ∃ S b v L : Int, minimum n k+g ≤ S ∧ 0 ≤ g ∧ g ≤ E n ∧
    S ≤ (n-k)*k+E n ∧ 0 ≤ v ∧ 40*(n-k)*k+45*S+360*b+36*v ≤ 45*price8 n ∧
    (n-k)*(n-k-1) ≤ L+S ∧ 15*L ≤ W (n-k)*b+45*v ∧ d ≤ n-k+S

theorem classify (n k d g : Int) (hl : 258 ≤ n) (hu : n ≤ 266)
    (hk : 1 ≤ k) (hm : 161 ≤ n-k) (h : 4 ≤ k → Cover n k d g) :
    Small (n-k) k ∨ (scan n k = true ∧ d ≤ cap n k ∧ g ≤ omitted n k) := by
  by_cases small : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,small⟩) hk)
  obtain ⟨S,b,v,L,hlo,hg,he,hhi,hv,hJ,hL,hM,hD⟩ := (h (by omega)).count
  have hw : 450 ≤ W (n-k) := by
    unfold W
    split
    · omega
    · split <;> omega
  have hb : S ≤ bound n k := price_clear _ _ _ _ _ _ _ _ hw hv hJ hL hM
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    k (belongs (by omega) (by omega))
  unfold test at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (yes|no)|good
  · exact Or.inl yes
  · omega
  · unfold cap omitted
    exact Or.inr ⟨good,by omega,by omega⟩

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ cap n k)
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n k) :
    x ≤ M n k ∨ n-k-8 ≤ x := by
  apply Classical.byContradiction
  intro hh
  have := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 x
    (belongs (by omega) (by omega)))
  omega

theorem reinsertion (n k s r : Int) (hl : 258 ≤ n) (ht : scan n k = true)
    (hs : 0 ≤ s) (hs' : s ≤ 5) (hr : 0 ≤ r)
    (havg : (n-k-s)*r ≤ (n-k-s+r)*M n k) : 0 < margin (n-k-s) (k+s) r := by
  let m := n-k
  let v := rad n k
  obtain ⟨hm,hk,hk',hfour,_,_,_,hv,hb,hv'⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hm' : m = n-k := rfl
  have h₀ : 132-k ≤ M n k ∧ M n k ≤ 133-k := by unfold M; split <;> omega
  have h₁ : r ≤ v := by
    apply (Int.le_ediv_iff_mul_le (show 0 < n-k-5-M n k by omega)).2
    by_cases small : r ≤ M n k
    · have ha := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ n-k-5-M n k by omega)
      have hq := Int.mul_nonneg (show 0 ≤ M n k by omega) (show 0 ≤ M n k by omega)
      rw [show M n k*(n-k-5-M n k) = (n-k-5)*M n k-M n k*M n k by grind] at ha
      omega
    have ha := Int.mul_nonneg (show 0 ≤ 5-s by omega) (show 0 ≤ r-M n k by omega)
    have he : r*(n-k-5-M n k) = (n-k-5)*M n k + ((n-k-s)*r-(n-k-s+r)*M n k) -
        (5-s)*(r-M n k) := by grind
    omega
  have h₂ := Int.mul_nonneg hs (show 0 ≤ n-4*k+6-2*s by omega)
  have h₃ := Int.mul_nonneg hr (show 0 ≤ 25-5*s by omega)
  have eq : margin (n-k-s) (k+s) r = base m k + r*(2*m-3*k-28-2*r) +
      s*(n-4*k+6-2*s)+r*(25-5*s) := by unfold margin base m; grind
  have hq : 0 < base m k + r*(2*m-3*k-28-2*r) := by
    by_cases hp : 0 ≤ 2*m-3*k-28-2*r
    · have := Int.mul_nonneg hr hp
      change 0 < base m k at hb
      omega
    have h₄ := Int.mul_nonneg (show 0 ≤ v-r by omega)
      (show 0 ≤ 2*(v+r)-(2*m-3*k-28) by omega)
    change 0 < base m k+v*(2*m-3*k-28-2*v) at hv'
    have he : r*(2*m-3*k-28-2*r) = v*(2*m-3*k-28-2*v)+
        (v-r)*(2*(v+r)-(2*m-3*k-28)) := by grind
    omega
  omega

end OrchardAugment
#print axioms OrchardAugment.augmented
#print axioms OrchardAugment.scaled_price
#print axioms OrchardAugment.checked
#print axioms OrchardAugment.classify
#print axioms OrchardAugment.gap
#print axioms OrchardAugment.reinsertion
