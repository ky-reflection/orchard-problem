import research.translation.RationalPrimitive

noncomputable section
open Polynomial
namespace Orchard.RealRows.TheoremC.Spectrum.Primitive
variable {K : Type*} [Field K] [CharZero K] {a b H : K[X]} {r : K}

/- Includes isolated real nodes H(r) < 0 as well as split nodes.
No argument about real branches at the node is used. -/
set_option maxHeartbeats 800000 in
theorem node (hr : H.eval r ≠ 0) (hb : b ≠ 0) (cop : IsCoprime b a)
    (eq : Equation ((X-C r)^2*H) a b) : False := by
  let L := X-C r
  have nz : L ≠ 0 := X_sub_C_ne_zero _
  have dl : derivative L = 1 := by simp [L]
  have zl : L.eval r = 0 := by simp [L]
  change Equation (L^2*H) a b at eq
  unfold Equation at eq
  rw [derivative_mul,derivative_pow,dl,show (2:ℕ)-1=1 by decide,pow_one,
    show C ((2:ℕ):K) = 2 by rw [map_natCast]; norm_num] at eq
  have z : b.eval r = 0 := by
    have e := congrArg (eval r) eq
    simp [eval_mul,eval_pow,zl] at e
    exact e
  have an : a.eval r ≠ 0 := by
    obtain ⟨u,v,k⟩ := cop
    intro f
    have e := congrArg (eval r) k
    simp [eval_mul,z,f] at e
  obtain ⟨c,hc,m⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb r
  have cn : c.eval r ≠ 0 := fun h => m (dvd_iff_isRoot.mpr h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show b.rootMultiplicity r ≠ 0 by
      intro u
      rw [u,pow_zero,one_mul] at hc
      exact cn (hc ▸ z))
  rw [hn] at hc
  change b = L^(n+1)*c at hc
  rw [hc,derivative_mul,derivative_pow,dl,Nat.add_sub_cancel,pow_succ] at eq
  have red : 2*L*H*derivative a*c - 2*H*a*(C ((n+1:ℕ):K)*c+L*derivative c)
      + (2*H+L*derivative H)*a*c = 2*L^n*c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero (n+2) nz)
    rw [pow_add]
    linear_combination eq
  have k := congrArg (eval r) red
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,zl,zero_mul,mul_zero,add_zero,
    eval_ofNat,Nat.cast_add,Nat.cast_one] at k
  by_cases h : n = 0
  · rw [h,pow_zero] at k
    apply (mul_ne_zero (show (2:K) ≠ 0 by norm_num) (pow_ne_zero 2 cn))
    push_cast at k
    linear_combination -k
  rw [zero_pow h] at k
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (2:K) ≠ 0 by norm_num)
    (Nat.cast_ne_zero.mpr h)) hr) an) cn
  linear_combination -k
end Orchard.RealRows.TheoremC.Spectrum.Primitive
