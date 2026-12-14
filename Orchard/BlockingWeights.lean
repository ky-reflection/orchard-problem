import Orchard.Blocking
import Orchard.Dual

/-!
# Weights for projectively blocked arcs

Write f(p,q) = (1−u(p,q))p + u(p,q)q. Remove the blocker of pq
and multiply its signed areas relative to pq over the remaining
blockers. Reading this product from p and from q yields the same
product of the remaining pencil coefficients. The reciprocal of the
full pencil product gives nonzero weights with opposite weighted
values on every pair through a blocker.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small
open KM Dual

structure Ratios (I B : Finset Point) (f : Point → Point → Point) (u : Point → Point → ℝ)
    : Prop extends Blocking I B f where
  nonzero : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → u p q ≠ 0
  first : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
    (f p q).1 - p.1 = u p q * (q.1-p.1)
  second : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
    (f p q).2 - p.2 = u p q * (q.2-p.2)

variable {I B : Finset Point} {p q r a b : Point} {f : Point → Point → Point}
  {u : Point → Point → ℝ}

theorem Blocking.ratios (h : Blocking I B f) : ∃ u, Ratios I B f u := by
  have he (p q : Point) : ∃ v : ℝ, p ∈ I → q ∈ I → p ≠ q → v ≠ 0 ∧
      (f p q).1 - p.1 = v * (q.1-p.1) ∧ (f p q).2 - p.2 = v * (q.2-p.2) := by
    by_cases e : p ∈ I ∧ q ∈ I ∧ p ≠ q
    · obtain ⟨hp,hq,hne⟩ := e
      have hb := h.belongs _ hp _ hq hne
      obtain ⟨v,hv,_,hx,hy⟩ := ratio_of_third hne (h.aligned _ hp _ hq hne)
        (h.apart hp hb).symm (h.apart hq hb).symm
      exact ⟨v,fun _ _ _ => ⟨hv,hx,hy⟩⟩
    exact ⟨0,fun hp hq hne => False.elim (e ⟨hp,hq,hne⟩)⟩
  choose u hu using he
  exact ⟨u,h,fun p hp q hq hne => (hu p q hp hq hne).1,
    fun p hp q hq hne => (hu p q hp hq hne).2.1,
    fun p hp q hq hne => (hu p q hp hq hne).2.2⟩

def pencilProduct (I : Finset Point) (u : Point → Point → ℝ) (p : Point) :=
  ∏ q ∈ I.erase p, u p q

def weight (I : Finset Point) (u : Point → Point → ℝ) (p : Point) :=
  (pencilProduct I u p)⁻¹

namespace Ratios
variable (h : Ratios I B f u)
include h

theorem product_ne (hp : p ∈ I) : pencilProduct I u p ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro q hq
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact h.nonzero _ hp _ hq hne.symm

theorem weight_ne (hp : p ∈ I) : weight I u p ≠ 0 :=
  inv_ne_zero (h.product_ne hp)

theorem add_one (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    u p q + u q p = 1 := by
  have hx := h.first _ hp _ hq hne
  have hy := h.second _ hp _ hq hne
  have hx' := h.first _ hq _ hp hne.symm
  have hy' := h.second _ hq _ hp hne.symm
  rw [h.swap hp hq hne] at hx' hy'
  by_contra he
  have hn := sub_ne_zero.mpr he
  apply hne
  refine Prod.ext (sub_eq_zero.mp ?_) (sub_eq_zero.mp ?_)
  · apply (mul_eq_zero.mp (show (u p q+u q p-1)*(p.1-q.1) = 0 by
      linear_combination hx - hx')).resolve_left hn
  apply (mul_eq_zero.mp (show (u p q+u q p-1)*(p.2-q.2) = 0 by
    linear_combination hy - hy')).resolve_left hn

theorem value (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) (x : V) :
    val (f p q) x = u q p * val p x + u p q * val q x := by
  have he := h.add_one hp hq hne
  rw [show u q p = 1-u p q by linarith]
  unfold Dual.val
  linear_combination x.x*(h.first _ hp _ hq hne) + x.y*(h.second _ hp _ hq hne)

theorem areas (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) (ha : area a b p = 0) :
    ∏ z ∈ B.erase (f p q), area a b z =
      (∏ r ∈ (I.erase p).erase q, u p r) * ∏ r ∈ (I.erase p).erase q, area a b r := by
  rw [← h.remaining hp hq hne,prod_image,← prod_mul_distrib]
  · apply prod_congr rfl
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp (mem_erase.mp hr).2
    simp only [area,wedge,vec] at ha ⊢
    linear_combination (1-u p r)*ha + (b.1-a.1)*(h.second _ hp _ hr hne.symm) -
      (b.2-a.2)*(h.first _ hp _ hr hne.symm)
  exact (h.inject hp).mono (show (↑((I.erase p).erase q) : Set Point) ⊆ ↑(I.erase p)
    from fun _ hr => (mem_erase.mp hr).2)

theorem ratio (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    pencilProduct I u p * u q p = pencilProduct I u q * u p q := by
  have ha := h.areas hp hq hne (area_eq_zero.mpr (left_mem_line p q))
  have hb := h.areas hq hp hne.symm (area_eq_zero.mpr (right_mem_line p q))
  have hcomm : (I.erase q).erase p = (I.erase p).erase q := by
    ext r
    simp only [mem_erase]
    tauto
  rw [h.swap hp hq hne,hcomm] at hb
  have hz : ∏ r ∈ (I.erase p).erase q, area p q r ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro r hr
    obtain ⟨hrq,hr⟩ := mem_erase.mp hr
    obtain ⟨hrp,hr⟩ := mem_erase.mp hr
    exact fun he => (h.arc _ hp _ hq hne _ hr (area_eq_zero.mp he)).elim hrp hrq
  have he := mul_right_cancel₀ hz (ha.symm.trans hb)
  have hm : q ∈ I.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
  have hn : p ∈ I.erase q := mem_erase.mpr ⟨hne,hp⟩
  rw [pencilProduct,pencilProduct,← mul_prod_erase _ (u p) hm,← mul_prod_erase _ (u q) hn,
    he,hcomm]
  ring

theorem cancellation (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) {x : V}
    (hx : val (f p q) x = 0) :
    weight I u p * val p x + weight I u q * val q x = 0 := by
  rw [h.value hp hq hne] at hx
  have he := h.ratio hp hq hne
  have hg : (pencilProduct I u p * u q p) ≠ 0 :=
    mul_ne_zero (h.product_ne hp) (h.nonzero _ hq _ hp hne.symm)
  apply mul_left_cancel₀ hg
  rw [mul_add,mul_zero,mul_comm (pencilProduct I u p) _,← mul_assoc,← mul_assoc]
  rw [weight,weight,mul_assoc (u q p) _ (pencilProduct I u p)⁻¹,
    mul_inv_cancel₀ (h.product_ne hp),mul_one]
  rw [mul_comm (u q p) (pencilProduct I u p),he,mul_comm (pencilProduct I u q) _,
    mul_assoc (u p q) _ (pencilProduct I u q)⁻¹,
    mul_inv_cancel₀ (h.product_ne hq),mul_one]
  exact hx

end Ratios
end Orchard.Small

#print axioms Orchard.Small.Ratios.ratio
#print axioms Orchard.Small.Ratios.cancellation
