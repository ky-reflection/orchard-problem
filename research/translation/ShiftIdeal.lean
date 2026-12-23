import research.translation.FiniteShift

/-! A proper ideal may encode identities on a common open subarc.
No differential field or analytic continuation is assumed here. -/
noncomputable section
open Polynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Shift

variable {K : Type*} [Field K] [CharZero K] {P : K[X]} {ι : Type*} {s : Finset ι}

/-- Pull coefficients back and shift the variable. -/
def transport (σ : K ≃+* K) (c : K) : K[X] ≃+* K[X] :=
  (mapEquiv σ).trans (taylorEquiv c).toRingEquiv

/-- Many different shifts of the same equation cannot all vanish
modulo one proper ideal. The ideal need not be prime. -/
theorem ideal_bound (p : P ≠ 0)
    (σ : ι → K ≃+* K) (c : ι → K)
    (distinct : Set.InjOn c ↑s)
    (fix : ∀ i ∈ s, ∀ j ∈ s, (σ i) (c j) = c j)
    (period : ∀ i ∈ s, ∀ j ∈ s, ∃ m : ℕ, 0 < m ∧ ∀ F : K[X],
      (mapEquiv ((σ i).trans (σ j).symm))^[m] F = F)
    (I : Ideal K[X]) (proper : I ≠ ⊤)
    (vanish : ∀ i ∈ s, (transport (σ i) (c i)).symm P ∈ I) :
    s.card ≤ P.natDegree := by
  let g := Submodule.IsPrincipal.generator I
  have span : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  obtain ⟨F,mon,irr,d⟩ := exists_monic_irreducible_factor g
    (fun u => proper (span.symm.trans (Ideal.span_singleton_eq_top.mpr u)))
  apply translated_factors p mon irr σ c distinct fix
  · intro i hi j hj
    obtain ⟨m,pos,u⟩ := period i hi j hj
    exact ⟨m,pos,u F⟩
  intro i hi
  have a := vanish i hi
  rw [← span,Ideal.mem_span_singleton] at a
  have b := _root_.map_dvd (transport (σ i) (c i)) (d.trans a)
  rw [RingEquiv.apply_symm_apply] at b
  exact b

end Orchard.RealRows.TheoremC.Spectrum.Shift
