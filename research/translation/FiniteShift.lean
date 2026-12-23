import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Finite-order coefficient translations cannot absorb nonzero additive
shifts of the variable. This is independent of the projective geometry. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Shift
variable {K : Type*} [Field K] [CharZero K] {F P : K[X]}

theorem no_period (h : 0 < F.natDegree) {c : K} (n : c ≠ 0)
    (e : taylor c F = F) : False := by
  have period_eval (m : ℕ) : F.eval (m*c) = F.eval 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← taylor_eval,e,ih]
  have inj : Function.Injective (fun m : ℕ => (m:K)*c) :=
    fun _ _ eq => Nat.cast_injective (mul_right_cancel₀ n eq)
  have eq : F = C (F.eval 0) := eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective inj).mono (by
      rintro _ ⟨m,rfl⟩
      simp only [Set.mem_ofPred_eq,eval_C,period_eval]))
  rw [eq,natDegree_C] at h
  exact (lt_irrefl _ h)

theorem no_shift (h : 0 < F.natDegree) (σ : K ≃+* K) {c : K}
    (n : c ≠ 0) (fix : σ c = c) {m : ℕ} (pos : 0 < m)
    (period : (mapEquiv σ)^[m] F = F) :
    F.map (σ : K →+* K) ≠ taylor c F := by
  intro e
  have aux (r : ℕ) : (mapEquiv σ)^[r] F = taylor (r*c) F := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih]
      change (taylor _ _).map (σ : K →+* K) = _
      rw [map_taylor,e,taylor_taylor,map_mul,map_natCast,Nat.cast_succ,add_mul,one_mul]
      simp [fix]
  exact no_period h (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') n)
    ((aux m).symm.trans period)

variable {ι : Type*} {s : Finset ι}

omit [CharZero K] in
theorem packing (p : P ≠ 0) (f : ι → K[X])
    (mon : ∀ i ∈ s, (f i).Monic) (irr : ∀ i ∈ s, Irreducible (f i))
    (distinct : Set.InjOn f ↑s) (dv : ∀ i ∈ s, f i ∣ P) :
    s.card ≤ P.natDegree := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨Q,rfl⟩ := dv a (mem_insert_self _ _)
    have ne := right_ne_zero_of_mul p
    have rest := ih ne (fun i hi => mon i (mem_insert_of_mem hi))
      (fun i hi => irr i (mem_insert_of_mem hi)) (distinct.mono (by exact subset_insert _ _))
      (by
        intro i hi
        have hi' : i ∈ insert a s := mem_insert_of_mem hi
        apply ((irr i hi').prime.dvd_or_dvd (dv i hi')).resolve_left
        intro h
        have eq := eq_of_monic_of_associated (mon i hi') (mon a (mem_insert_self _ _))
          ((irr i hi').associated_of_dvd (irr a (mem_insert_self _ _)) h)
        exact ha ((distinct hi' (mem_insert_self _ _) eq) ▸ hi))
    have d := (irr a (mem_insert_self _ _)).natDegree_pos
    rw [card_insert_of_notMem ha,natDegree_mul (left_ne_zero_of_mul p) ne]
    omega

/-- A family of translates of one irreducible relation dividing a
fixed nonzero polynomial has at most its degree many members. -/
theorem translated_factors (p : P ≠ 0) (mon : F.Monic) (irr : Irreducible F)
    (σ : ι → K ≃+* K) (c : ι → K)
    (distinct : Set.InjOn c ↑s)
    (fix : ∀ i ∈ s, ∀ j ∈ s, (σ i) (c j) = c j)
    (period : ∀ i ∈ s, ∀ j ∈ s, ∃ m : ℕ, 0 < m ∧
      (mapEquiv ((σ i).trans (σ j).symm))^[m] F = F)
    (dv : ∀ i ∈ s, taylor (c i) (F.map (σ i : K →+* K)) ∣ P) :
    s.card ≤ P.natDegree := by
  refine packing p (fun i => taylor (c i) (F.map (σ i : K →+* K))) (fun i _ => (mon.map _).comp_X_add_C _) (fun i _ =>
    (MulEquiv.irreducible_iff (taylorEquiv (c i))).mpr
      ((MulEquiv.irreducible_iff (mapEquiv (σ i))).mpr irr)) ?_ dv
  intro i hi j hj eq
  obtain ⟨m,pos,u⟩ := period i hi j hj
  have back (k : ι) (hk : k ∈ s) : (σ j).symm (c k) = c k :=
    (σ j).symm_apply_eq.mpr (fix j hj k hk).symm
  by_contra ne
  apply no_shift irr.natDegree_pos _ (sub_ne_zero.mpr
    (show c j ≠ c i from fun e => ne (distinct hi hj e.symm))) _ pos u
  · have e := congrArg (fun Q : K[X] => taylor (-c i) (Q.map ((σ j).symm : K →+* K))) eq
    simp only [map_taylor,Polynomial.map_map,RingEquiv.coe_toRingHom,back i hi,back j hj,
      taylor_taylor,neg_add_cancel,taylor_zero] at e
    have id : ((σ j).symm : K →+* K).comp (σ j : K →+* K) = RingHom.id K := by
      ext x; exact (σ j).symm_apply_apply x
    rw [id,Polynomial.map_id,add_comm,← sub_eq_add_neg] at e
    exact e
  rw [map_sub]
  simp only [RingEquiv.trans_apply,fix i hi j hj,fix i hi i hi,back i hi,back j hj]

end Orchard.RealRows.TheoremC.Spectrum.Shift
