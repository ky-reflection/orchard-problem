import triples.orchard_uniform

/- All numerical alternatives in the smooth cap. The verified scan only
   runs over counts of original points and a single loss parameter. -/
namespace OrchardNear
open OrchardLosses
set_option maxHeartbeats 480000000
set_option maxRecDepth 65000

def numbers (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map (fun (i:Nat) => lo + (i:Int))

theorem belongs {a lo hi : Int} (hl : lo ≤ a) (hu : a ≤ hi) : a ∈ numbers lo hi := by
  unfold numbers
  exact List.mem_map.mpr ⟨(a-lo).toNat,List.mem_range.mpr (by omega),by omega⟩

def bonus (n : Int) : Int := if n%3 = 0 then 2 else 0

def J8 (n : Int) : Int := 87*(n-bonus n)-630
def E (n : Int) : Int := 2*(n-4-bonus n)
def W (n m : Int) : Int :=
  if m ≤ 165 ∨ (n < 270 ∧ m ≤ 220) then 9*m+51 else 10*m+120

def bound (n k : Int) : Int :=
  let m := n-k
  let w := W n m
  ((9*J8 n-8*m*k)*w - 1080*m*(m-1))/(9*(w-120))

def D (n k : Int) : Int := (n-k) + min (bound n k) ((n-k)*k+E n)

def profit (m k x : Int) : Int :=
  2*m*k-2*k*k-6*m+2+x*(m-x)-6*k*x

def test (m k d e x : Int) : Bool :=
  decide (d < (m-x)*x) ||
    ((decide (5*m ≤ 8*x) || (decide (8*x ≤ 3*m) && decide (0 < profit m k x))) &&
     (decide (8*x ≤ 3*m) || decide (m-7 ≤ x) || decide (e < (m-x)*(x-2*k-2))))

def verified (n k : Int) : Bool :=
  let m := n-k
  let d := D n k
  let e := E n
  decide (200 ≤ m ∧ 0 ≤ e ∧ e < 7*(m-7-d/m-k-1) ∧ d < (m-6)*(m-12)) &&
    (numbers 0 m).all (test m k d e)

def check (n k : Int) : Bool :=
  let m := n-k
  decide (204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
  decide (bound n k < max 0 (k*(m-k+1))) || verified n k

def highest (n : Int) := if n ≤ 281 then n-161 else 102

theorem scan : (numbers 267 558).all (fun n =>
    (numbers 4 (highest n)).all (check n)) = true := by decide +kernel

#print axioms OrchardNear.scan
end OrchardNear
