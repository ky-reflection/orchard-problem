import Orchard.SpectrumFourier
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Nontrivial characters of large modulus for the angular argument

When a finitely generated group is infinite, a nonzero free summand
gives unitary characters arbitrarily close to the trivial character on
a finite set. In a finite group the cubic moment gives the bound.
Neither construction needs a cyclic quotient of bounded kernel.
-/

noncomputable section

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G]

/-- A free coordinate of an infinite finitely generated abelian group. -/
theorem exists_integer_coordinate [AddGroup.FG G] [Infinite G] :
    ∃ f : G →+ ℤ, ∃ x : G, f x = 1 := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  cases n with
  | zero =>
    have : Unique (Fin 0 →₀ ℤ) := { uniq := by subsingleton }
    have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    let g := (f.trans AddEquiv.uniqueProd).trans (DirectSum.addEquivProd _)
    have : Finite G := Finite.of_injective g g.injective
    exact (not_finite G).elim
  | succ n =>
    let g : G →+ ℤ := (Finsupp.applyAddHom 0).comp ((AddMonoidHom.fst _ _).comp f.toAddMonoidHom)
    refine ⟨g, f.symm (Finsupp.single 0 1, 0), ?_⟩
    change (f (f.symm _)).1 0 = 1
    rw [f.apply_symm_apply]
    exact Finsupp.single_eq_same

def freeCharacter (f : G →+ ℤ) (t : ℝ) : AddChar G ℂ where
  toFun x := Complex.exp (↑(t * (f x : ℝ)) * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    rw [map_add, Int.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem freeCharacter_continuous (f : G →+ ℤ) (a : G) :
    Continuous (fun t : ℝ => freeCharacter f t a) := by
  have h₀ : Continuous (fun t : ℝ => t * (f a : ℝ)) := continuous_id.mul continuous_const
  have h₁ : Continuous (fun t : ℝ => (↑(t * (f a : ℝ)) : ℂ)) := Complex.continuous_ofReal.comp h₀
  have h₂ : Continuous (fun t : ℝ => (↑(t * (f a : ℝ)) : ℂ) * Complex.I) := h₁.mul continuous_const
  exact Complex.continuous_exp.comp h₂

theorem exists_large_character_infinite [AddGroup.FG G] [Infinite G]
    (A : Finset G) {r : ℝ} (hr : r < 3 * A.card) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ (∀ x, ‖χ x‖ = 1) ∧ r < 3 * ‖characterSum A χ‖ := by
  obtain ⟨f, x, hx⟩ := exists_integer_coordinate (G := G)
  let F : ℝ → ℝ := fun t => 3 * ‖characterSum A (freeCharacter f t)‖
  have hc : ContinuousAt F 0 := by
    have h : Continuous (fun t => characterSum A (freeCharacter f t)) :=
      continuous_finsetSum A (fun a _ => freeCharacter_continuous f a)
    exact (continuous_const.mul h.norm).continuousAt
  have h₀ : freeCharacter f 0 = 0 := by
    ext a
    change Complex.exp (↑((0 : ℝ) * (f a : ℝ)) * Complex.I) = 1
    simp
  have hF : r < F 0 := by simpa only [F, h₀, characterSum_zero, Complex.norm_natCast] using hr
  have hev := continuousAt_const.eventually_lt hc hF
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (show 0 < b from hb) Real.pi_pos)
  obtain ⟨htb, htp⟩ := lt_min_iff.mp ht'
  refine ⟨freeCharacter f t, ?_, fun _ => Complex.norm_exp_ofReal_mul_I _, hb' ⟨ht, htb⟩⟩
  intro he
  have hx' : Complex.exp (↑(t * (f x : ℝ)) * Complex.I) = 1 :=
    congrArg (fun χ : AddChar G ℂ => χ x) he
  rw [hx, Int.cast_one, mul_one] at hx'
  have hap := congrArg Complex.arg hx'
  rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr (by
    constructor <;> linarith only [ht, htp]), Complex.arg_one] at hap
  exact ht.ne' hap

variable [DecidableEq G]

/-- The quantitative implication in the finite group branch. -/
theorem exists_large_character_finite [Fintype G] (κ : G) (A : Finset G)
    (ha : A.Nonempty) {r : ℤ} (hu : A.card < Fintype.card G)
    (hd : 3 * ((missingPairs κ A).card : ℤ) * Fintype.card G ≤
      (3 * (A.card : ℤ) - r) * A.card * ((Fintype.card G : ℤ) - A.card)) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ (∀ x, ‖χ x‖ = 1) ∧ (r : ℝ) ≤ 3 * ‖characterSum A χ‖ := by
  obtain ⟨χ, hχ, he⟩ := exists_large_character κ A ha hu
  refine ⟨χ, hχ, AddChar.norm_apply χ, ?_⟩
  have hd' := Int.cast_le (R := ℝ) |>.mpr hd
  push_cast at hd'
  have hp : 0 < (A.card : ℝ) * ((Fintype.card G : ℝ) - A.card) :=
    mul_pos (by exact_mod_cast ha.card_pos) (sub_pos.mpr (by exact_mod_cast hu))
  apply le_of_mul_le_mul_left _ hp
  linarith only [he, hd']

/-- The finite quantitative test is needed only when the group is finite. -/
theorem exists_angular_character [AddGroup.FG G] (κ : G) (A : Finset G)
    (ha : A.Nonempty) {r : ℤ} (hr : r < 3 * (A.card : ℤ))
    (hfin : ∀ _ : Fintype G, A.card < Fintype.card G ∧
      3 * ((missingPairs κ A).card : ℤ) * Fintype.card G ≤
        (3 * (A.card : ℤ) - r) * A.card * ((Fintype.card G : ℤ) - A.card)) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ (∀ x, ‖χ x‖ = 1) ∧ (r : ℝ) ≤ 3 * ‖characterSum A χ‖ := by
  cases finite_or_infinite G with
  | inl h =>
    let _ := Fintype.ofFinite G
    exact exists_large_character_finite κ A ha (hfin _).1 (hfin _).2
  | inr h =>
    obtain ⟨χ, hχ, hn, ht⟩ := exists_large_character_infinite A
      (r := (r : ℝ)) (by exact_mod_cast hr)
    exact ⟨χ, hχ, hn, ht.le⟩

end Orchard

#print axioms Orchard.exists_integer_coordinate
#print axioms Orchard.exists_large_character_infinite
#print axioms Orchard.exists_large_character_finite
#print axioms Orchard.exists_angular_character
