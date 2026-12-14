import Orchard.ArcRangeDirect

/-!
# The small complement from 282 onward

After the quarter test, a complement of at most 62 leaves 198
integer pairs. A common choice of angular parameters works for
all of them. At larger complements a single eight-unit price
inequality suffices up to 118.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (numbers belongs)

set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

def candidate (n m : Int) : Frame :=
  let k := n-m
  let r := 3*m-4*k-20
  let H := m-6
  ⟨n,m,r,min ((H-1)/2) ((7*r-1)/30),2*k+8,H⟩

def band (n lo hi : Int) : Bool :=
  (numbers lo hi).all (fun k => check (candidate n (n-k)))

theorem small : (numbers 282 323).all
    (fun n => band n ((n-14)/5+1) 62) = true := by decide +kernel

theorem verified {n m : Int} (hn : 282 ≤ n) (hk : n-m ≤ 62) (hm : m < 4*(n-m)+14) :
    check (candidate n m) = true := by
  have hb := List.all_eq_true.mp small n (belongs hn (by omega))
  have hh := List.all_eq_true.mp hb (n-m) (belongs (by omega) hk)
  change check (candidate n (n-(n-m))) = true at hh
  rw [show n-(n-m)=m by omega] at hh
  exact hh

theorem simple_price {n m : Int} (hn : 282 ≤ n) (hk : n-m ≤ 118)
    (hp : 8*m*(n-m)+9*m*(n-m+8)-9*(n-m)*(n-m-1) ≤ 9*(87*n-630)) :
    n-m ≤ 62 := by
  by_cases h : n-m ≤ 62
  · exact h
  have h₁ := Int.mul_nonneg (show 0 ≤ n-282 by omega) (show 0 ≤ 17*(n-m)-711 by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ n-m-63 by omega) (show 0 ≤ 3093-26*(n-m) by omega)
  have he : 8*m*(n-m)+9*m*(n-m+8)-9*(n-m)*(n-m-1)-9*(87*n-630) =
      27+(n-282)*(17*(n-m)-711)+(n-m-63)*(3093-26*(n-m)) := by grind
  omega

end Orchard.ArcRange

#print axioms Orchard.ArcRange.small
#print axioms Orchard.ArcRange.verified
#print axioms Orchard.ArcRange.simple_price
