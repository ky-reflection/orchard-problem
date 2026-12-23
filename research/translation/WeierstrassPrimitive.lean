import research.translation.NodePrimitive
import research.translation.PrimitiveDescent
import Mathlib.FieldTheory.RatFunc.Basic

noncomputable section
open Polynomial
namespace Orchard.RealRows.TheoremC.Spectrum.Primitive
variable {K : Type*} [Field K] [CharZero K] {P H : K[X]} {r : K}

abbrev embed {K : Type*} [Field K] := algebraMap K[X] (RatFunc K)

/-- Formal rational derivative using the reduced quotient. -/
def rate (B : RatFunc K) : RatFunc K :=
  embed (derivative B.num * B.denom - B.num * derivative B.denom) / (embed B.denom)^2

/- Agreement with the quotient rule even before cancelling common factors. -/
omit [CharZero K] in
theorem rate_quotient (a b : K[X]) (hb : b ≠ 0) :
    rate (embed a / embed b) =
      embed (derivative a * b - a * derivative b) / (embed b)^2 := by
  let y := embed a / embed b
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  have hn : embed y.denom ≠ 0 := (map_ne_zero_iff _ inj).mpr y.denom_ne_zero
  have n : embed b ≠ 0 := (map_ne_zero_iff _ inj).mpr hb
  have e : y.num*b = y.denom*a := by
    apply inj
    change embed _ = embed _
    rw [map_mul,map_mul,mul_comm _ (embed a)]
    exact (div_eq_div_iff hn n).mp y.num_div_denom
  have f := congrArg derivative e
  rw [derivative_mul,derivative_mul] at f
  change rate y = _
  rw [rate,div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ n),← map_pow,← map_pow,
    ← map_mul,← map_mul]
  apply congrArg embed
  linear_combination y.denom*b*f - (derivative y.denom*b+y.denom*derivative b)*e

omit [CharZero K] in
theorem cleared {B : RatFunc K}
    (h : 2*embed P*rate B + embed (derivative P)*B = 2) :
    Equation P B.num B.denom := by
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  have bn : embed B.denom ≠ 0 := (map_ne_zero_iff _ inj).mpr B.denom_ne_zero
  have xb : embed B.num = B * embed B.denom := (div_eq_iff bn).mp B.num_div_denom
  unfold rate at h
  unfold Equation
  apply inj
  change embed _ = embed _
  simp only [map_mul,map_add,map_pow,map_ofNat]
  field_simp at h
  rw [xb]
  linear_combination h

theorem smooth_obstruction (hp : P.natDegree = 3) (hs : Squarefree P) (B : RatFunc K) :
    2*embed P*rate B + embed (derivative P)*B ≠ 2 :=
  fun h => squarefree hp hs B.denom_ne_zero B.isCoprime_num_denom.symm (cleared h)

theorem node_obstruction (hr : H.eval r ≠ 0) (B : RatFunc K) :
    2*embed ((X-C r)^2*H)*rate B + embed (derivative ((X-C r)^2*H))*B ≠ 2 :=
  fun h => node hr B.denom_ne_zero B.isCoprime_num_denom.symm (cleared h)
end Orchard.RealRows.TheoremC.Spectrum.Primitive
