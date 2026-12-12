import triples.orchard_credit
import triples.orchard_augment

/- On the price-nine cover an internal pivot has only eight other
   smooth positions available on a different cubic. At an external
   pivot nine are available. Use the two actual systems in all counts. -/
namespace OrchardScale
open OrchardChains (ints)
open OrchardMesh (Z delta profiles)
open OrchardCredit (H18)
open OrchardNear (belongs)
set_option maxHeartbeats 20000000
set_option maxRecDepth 7000

def J2 (n : Int) := 191*(n-delta n)-1394
def W (a : Int) := 9*a+21
def U (n a : Int) := (n-a)*(a-(n-a)+1)
def den (a : Int) := 9*(W a-120)
def spare (n a : Int) :=
  (9*(85*(n-delta n)-620)-8*a*(n-a))*W a-1080*a*(a-1)-den a*U n a

/-- The complementary mixed count for x ≤ 40. The positive curves other
    than the largest have size at most 49 and rate at most 23. -/
theorem mixed (t jI jO z b Y P O e : Int)
    (hi : 2*t ≤ 40*jI) (ho : 2*t ≤ 7*jO+z+b) (hb : 0 ≤ b)
    (hy : 0 ≤ Y) (hz : 0 ≤ z) (hp : 0 ≤ P) (hv : 6*z ≤ 4*(O-P))
    (he : e ≤ 6*t+Y+P-6*b-18*(jI+jO)) (hr : e ≤ 5*(jI+jO)) :
    3*e ≤ 3*Y+5*O := by omega

/-- The inputs O, v, S, g, z, L, b are totals across both systems.
    v counts missing pure directions, z cross nontriple pairs and
    g ordered nontriple partners inside the largest smooth set. -/
def Payment (n a O v : Int) : Prop :=
  let k := n-a
  ∃ S g z L b : Int, 0 ≤ O ∧ 0 ≤ v ∧ 0 ≤ g ∧ g+2*z ≤ 4*(n-delta n-4) ∧
    2*U n a+O+g ≤ S ∧ 80*a*k+45*S+360*b+36*v ≤ 40*J2 n+5*(g+z) ∧
    2*a*(a-1) ≤ L+S ∧ 15*L ≤ W a*b+45*v

theorem paid (n a O v : Int) (ha : 148 ≤ a) (h : Payment n a O v) :
    (3*O+v)*den a ≤ 6*spare n a := by
  obtain ⟨S,g,z,L,b,_,hv,hg,hbad,hS,hJ,hL,hM⟩ := h
  let w := W a
  have hw : 1200 ≤ w := by unfold w W; omega
  have h₁ := Int.mul_nonneg (show 0 ≤ w by omega)
    (show 0 ≤ 40*J2 n+5*(g+z)-(80*a*(n-a)+45*S+360*b+36*v) by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ 42*w-28800 by omega) hv
  have h₃ := Int.mul_nonneg (show 0 ≤ 90*(w-120) by omega)
    (show 0 ≤ S-2*U n a-O-g by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ 85*w-10800 by omega) hg
  have h₅ := Int.mul_nonneg (show 0 ≤ 5*w by omega)
    (show 0 ≤ 4*(n-delta n-4)-g-2*z by omega)
  have eq : 10*(6*spare n a-(3*O+v)*den a) =
      6*(w*(40*J2 n+5*(g+z)-(80*a*(n-a)+45*S+360*b+36*v))) +
      2160*(W a*b+45*v-15*L) + 32400*(L+S-2*a*(a-1)) +
      3*((42*w-28800)*v+90*(w-120)*(S-2*U n a-O-g) +
          (85*w-10800)*g+5*w*(4*(n-delta n-4)-g-2*z)) := by
    unfold spare den J2
    dsimp [w]
    grind
  omega

def c (a : Int) : Int :=
  [7404,7422,7439,7453,7474,7491,7507,7524][(a-148).toNat]?.getD 0

def directOK (n a : Int) : Bool :=
  let p := c a
  decide (7000 ≤ p ∧ p ≤ 8000 ∧
    (50000-3*p)*spare n a < (30000*H18 n-3*p*Z n a)*den a) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => z.hull.all (fun h => decide (10000*(h.2-18*h.1) ≤ p*(h.2+4*h.1)))

theorem small_rates : profiles.all (fun z => decide (49 < z.a) ||
    z.hull.all (fun h => decide (h.2 ≤ 23*h.1))) = true := by decide +kernel

theorem direct_checked : (ints 258 260).all (fun n =>
    (ints 148 155).all (directOK n)) = true := by decide +kernel

theorem cost_checked : (ints 258 260).all (fun n =>
    (ints 156 160).all (fun a => decide (spare n a < 0))) = true := by decide +kernel

theorem reduce_size (n a O v : Int) (hl : 258 ≤ n) (hu : n ≤ 260) (ha : 160 ≥ a)
    (h : 156 ≤ a → Payment n a O v) : a ≤ 155 := by
  by_cases small : a ≤ 155
  · exact small
  have hc := h (by omega)
  have hs := paid _ _ _ _ (by omega) hc
  have hn := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cost_checked n
    (belongs hl hu)) a (belongs (by omega) ha))
  obtain ⟨_,_,_,_,_,ho,hv,_⟩ := hc
  have := Int.mul_nonneg (show 0 ≤ 3*O+v by omega) (show 0 ≤ den a by unfold den W; omega)
  omega

def Direct (n a : Int) : Prop :=
  ∃ B e e' Y O v : Int, Payment n a O v ∧ 0 ≤ Y ∧ Y ≤ v ∧
    B+Y+O ≤ 2*Z n a ∧ 2*H18 n ≤ e+e' ∧ 10000*e ≤ c a*B ∧ 3*e' ≤ 3*Y+5*O

theorem direct_exclusion (n a : Int) (hl : 258 ≤ n) (hu : n ≤ 260)
    (hb : 148 ≤ a) (ha : a ≤ 155) : ¬ Direct n a := by
  rintro ⟨B,e,e',Y,O,v,h,hy,hv,hZ,hH,he,he'⟩
  have hsp := paid _ _ _ _ hb h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp direct_checked n (belongs hl hu))
    a (belongs hb ha)
  obtain ⟨hp,hp',hlt⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  let p := c a
  have h₁ := Int.mul_nonneg (show 0 ≤ 9*p by unfold p; omega)
    (show 0 ≤ 2*Z n a-B-Y-O by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ 6*p-40000 by unfold p; omega) hy
  have h₃ := Int.mul_nonneg (show 0 ≤ 50000-3*p by unfold p; omega) (show 0 ≤ v-Y by omega)
  have eq : (50000-3*p)*(3*O+v) - 6*(30000*H18 n-3*p*Z n a) =
      9*p*(2*Z n a-B-Y-O)+(6*p-40000)*Y+(50000-3*p)*(v-Y)+
      9*(c a*B-10000*e)+30000*(3*Y+5*O-3*e')+90000*(e+e'-2*H18 n) := by
    unfold p
    grind
  have h₄ := Int.mul_le_mul_of_nonneg_right
    (show 6*(30000*H18 n-3*p*Z n a) ≤ (50000-3*p)*(3*O+v) by omega)
    (show 0 ≤ den a by unfold den W; omega)
  have h₅ := Int.mul_le_mul_of_nonneg_left hsp (show 0 ≤ 50000-3*p by unfold p; omega)
  rw [Int.mul_assoc 6, Int.mul_assoc (50000-3*p)] at h₄
  rw [show (50000-3*p)*(6*spare n a) = 6*((50000-3*c a)*spare n a) by unfold p; grind] at h₅
  unfold p at h₄ h₅
  omega

end OrchardScale
#print axioms OrchardScale.mixed
#print axioms OrchardScale.paid
#print axioms OrchardScale.small_rates
#print axioms OrchardScale.direct_checked
#print axioms OrchardScale.reduce_size
#print axioms OrchardScale.direct_exclusion
