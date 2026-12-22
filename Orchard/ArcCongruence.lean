import Orchard.ArcWindow

/-!
# Recovering ordinary equalities from angular congruences

Equal pair sums and equal successful triple sums give equal products
of the unit complex phases. Whenever the difference of the argument
sums has magnitude less than two pi, no nonzero multiple can occur.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Real

def unitAngle (u : ℝ) : ℂ := Complex.exp (↑u * Complex.I)

theorem unitAngle_add (u v : ℝ) : unitAngle (u+v) = unitAngle u * unitAngle v := by
  rw [unitAngle, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem unitAngle_equal {u v : ℝ} (h : unitAngle u = unitAngle v) (hd : |u-v| < 2*π) :
    u = v := by
  have ht : unitAngle (u-v) = 1 := by
    unfold unitAngle at h ⊢
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hc : cos (u-v) = 1 := by
    rw [unitAngle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at ht
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.one_re]
      using congrArg Complex.re ht
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hd).1 (abs_lt.mp hd).2).mp hc)

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b x y z t : G} {A U : Finset G} {ψ : G → ℝ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b)
include h

theorem phase_product :
    ∃ τ : ℂ,
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ U, x+y = z+t →
      unitAngle (ψ x+ψ y) = unitAngle (ψ z+ψ t)) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x+y+z = κ →
      unitAngle (ψ x+ψ y+ψ z) = τ) ∧
    (w.r:ℝ) ≤ 3 * ‖∑ x ∈ U, unitAngle (ψ x)‖ := by
  obtain ⟨f,τ,hl,rfl⟩ := h.realized
  let W := arcFactor U f τ
  have hr := h.ready.2.2.2.2.1
  have hn : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr (hl.factor_ne hr)
  let Z := W / (‖W‖:ℂ)
  have hz : ‖Z‖ = 1 := by
    rw [show Z = W/(‖W‖:ℂ) by rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hn]
  have he (x : G) : unitAngle (arcArg U f τ x) = f x * Z := by
    have hh := Complex.norm_mul_exp_arg_mul_I (f x * W)
    rw [norm_mul, hl.unit, one_mul] at hh
    unfold Z
    rw [← mul_div_assoc, eq_div_iff (Complex.ofReal_ne_zero.mpr hn), mul_comm]
    exact hh
  refine ⟨τ*Z^3,?_,?_,?_⟩
  · intro x hx y hy z hz t ht heq
    rw [unitAngle_add, unitAngle_add, he, he, he, he, mul_mul_mul_comm,
      hl.pairs _ hx _ hy _ hz _ ht heq, mul_mul_mul_comm]
  · intro x hx y hy z hz heq
    rw [unitAngle_add, unitAngle_add, he, he, he, ← hl.triple _ hx _ hy _ hz heq]
    ring
  · simp_rw [he]
    rw [← sum_mul, norm_mul, hz, mul_one]
    exact hl.modulus

theorem pair_eq (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (ht : t ∈ U) (he : x+y=z+t)
    (hd : |ψ x + ψ y - (ψ z + ψ t)| < 2*π) : ψ x + ψ y = ψ z + ψ t := by
  obtain ⟨_,hf,_,_⟩ := h.phase_product
  exact unitAngle_equal (hf _ hx _ hy _ hz _ ht he) hd

theorem triple_eq {x' y' z' : G} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hx' : x' ∈ U) (hy' : y' ∈ U) (hz' : z' ∈ U)
    (he : x+y+z=κ) (he' : x'+y'+z'=κ)
    (hd : |ψ x + ψ y + ψ z - (ψ x' + ψ y' + ψ z')| < 2*π) :
    ψ x + ψ y + ψ z = ψ x' + ψ y' + ψ z' := by
  obtain ⟨_,_,hf,_⟩ := h.phase_product
  exact unitAngle_equal ((hf _ hx _ hy _ hz he).trans (hf _ hx' _ hy' _ hz' he').symm) hd

theorem inside_pair (hx : x ∈ arcInside U ψ a b) (hy : y ∈ arcInside U ψ a b)
    (hz : z ∈ arcInside U ψ a b) (ht : t ∈ arcInside U ψ a b) (he : x+y=z+t) :
    ψ x + ψ y = ψ z + ψ t := by
  obtain ⟨hx,hx₁,hx₂⟩ := mem_arcInside.mp hx
  obtain ⟨hy,hy₁,hy₂⟩ := mem_arcInside.mp hy
  obtain ⟨hz,hz₁,hz₂⟩ := mem_arcInside.mp hz
  obtain ⟨ht,ht₁,ht₂⟩ := mem_arcInside.mp ht
  exact h.pair_eq hx hy hz ht he (abs_lt.mpr (by constructor <;> linarith [h.short]))

theorem endpoint_pair (hx : x ∈ arcInside U ψ a b) (hy : y ∈ arcInside U ψ a b)
    (he : y-x=b-a) : ψ x = ψ a ∧ ψ y = ψ b := by
  have hc := h.inside_pair hy (h.cover h.left) (h.cover h.right) hx
    (sub_eq_sub_iff_add_eq_add.mp he)
  have := (mem_arcInside.mp hx).2.1
  have := (mem_arcInside.mp hy).2.2
  constructor <;> linarith

theorem phase_injective (x y : G) (he : unitAngle (ψ x) = unitAngle (ψ y)) : ψ x = ψ y := by
  apply unitAngle_equal he
  exact abs_lt.mpr (by constructor <;> linarith [h.principal x,h.principal y])

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.phase_product
#print axioms Orchard.ArcWindow.pair_eq
#print axioms Orchard.ArcWindow.triple_eq
#print axioms Orchard.ArcWindow.inside_pair
#print axioms Orchard.ArcWindow.endpoint_pair
