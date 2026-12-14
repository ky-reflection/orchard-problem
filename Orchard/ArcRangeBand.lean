import Orchard.ArcRangeRefine

/-!
# Parity-dependent large-curve exclusion at 90 through 323

For even n the angular estimate applies for m ≥ 3k+14. For odd n
it applies for m ≥ 3k+21. The cases above the original quarter
boundary use the real quarter theorem directly.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (f numbers belongs)

set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

def wide (n m : Int) : Frame :=
  let k := n-m
  let r := 3*m-4*k-20
  let G := 2*f n-(if n%2=0 then 1 else 0)*k
  let L := if G < 7*(m-2*k-9) then (6:Int) else 7
  let H := m-L
  ⟨n,m,r,min ((H-1)/2) ((7*r-1)/30),2*k+2+L,H⟩

def offset (n : Int) : Int := if n%2=0 then 14 else 21

def row (n : Int) : Bool :=
  (numbers ((n-14)/5+1) ((n-offset n)/4)).all (fun k => refineCheck (wide n (n-k)))

theorem row90 : (numbers 90 119).all row = true := by decide +kernel
theorem row120 : (numbers 120 164).all row = true := by decide +kernel
theorem row165 : (numbers 165 199).all row = true := by decide +kernel
theorem row200 : (numbers 200 239).all row = true := by decide +kernel
theorem row240 : (numbers 240 266).all row = true := by decide +kernel
theorem row267 : (numbers 267 281).all row = true := by decide +kernel
theorem row282 : (numbers 282 303).all row = true := by decide +kernel
theorem row304 : (numbers 304 323).all row = true := by decide +kernel

theorem verifiedBand {n m : Int} (hn : 90 ≤ n) (hu : n ≤ 323)
    (hl : 3*(n-m)+offset n ≤ m) (hm : m < 4*(n-m)+14) :
    refineCheck (wide n m) = true := by
  have hr : row n = true := by
    by_cases h119 : n ≤ 119
    · exact List.all_eq_true.mp row90 n (belongs (by omega) h119)
    by_cases h164 : n ≤ 164
    · exact List.all_eq_true.mp row120 n (belongs (by omega) h164)
    by_cases h199 : n ≤ 199
    · exact List.all_eq_true.mp row165 n (belongs (by omega) h199)
    by_cases h239 : n ≤ 239
    · exact List.all_eq_true.mp row200 n (belongs (by omega) h239)
    by_cases h266 : n ≤ 266
    · exact List.all_eq_true.mp row240 n (belongs (by omega) h266)
    by_cases h281 : n ≤ 281
    · exact List.all_eq_true.mp row267 n (belongs (by omega) h281)
    by_cases h303 : n ≤ 303
    · exact List.all_eq_true.mp row282 n (belongs (by omega) h303)
    exact List.all_eq_true.mp row304 n (belongs (by omega) hu)
  have hh := List.all_eq_true.mp hr (n-m) (belongs (by omega) (by omega))
  change refineCheck (wide n (n-(n-m))) = true at hh
  rw [show n-(n-m)=m by omega] at hh
  exact hh

end Orchard.ArcRange

#print axioms Orchard.ArcRange.verifiedBand
