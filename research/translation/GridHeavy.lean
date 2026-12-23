import research.translation.Phase7Grid

/-! A direction with at most L labels leaves at most 3L points on short
fibres. At each point all other fibres charge disjoint sets of neighbours. -/
namespace Orchard.Grid

open Finset
open scoped Classical

noncomputable section

theorem direction_charge {X V : Type*} (U : Finset X) (D : Finset V)
    (f : V → X → ℤ) (bad : X → Finset X) (L : ℕ)
    (few : ∀ v ∈ D, (U.image (f v)).card ≤ L)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ v ∈ D, ∀ w ∈ D,
      f v x = f v y → f w x = f w y → v = w)
    (heavy : ∀ v ∈ D, ∀ x ∈ U,
      4 ≤ (U.filter fun y => f v y = f v x).card →
      ∀ y ∈ U, x ≠ y → f v y = f v x → y ∈ bad x)
    (large : 6 * L ≤ U.card) :
    3 * U.card * D.card ≤ 2 * ∑ x ∈ U, (bad x).card := by
  let heavySet (v : V) : Finset X :=
    U.filter fun x => 4 ≤ (U.filter fun y => f v y = f v x).card
  let lightSet (v : V) : Finset X :=
    U.filter fun x => ¬ 4 ≤ (U.filter fun y => f v y = f v x).card
  let heavyDir (x : X) : Finset V :=
    D.filter fun v => 4 ≤ (U.filter fun y => f v y = f v x).card
  have hheavy_v : ∀ v ∈ D, U.card ≤ 2 * (heavySet v).card := by
    intro v hv
    have hsplit : (heavySet v).card + (lightSet v).card = U.card :=
      card_filter_add_card_filter_not (fun x => 4 ≤ (U.filter fun y => f v y = f v x).card)
    have hsub_biUnion :
        lightSet v ⊆
          (U.image (f v)).biUnion fun c => (lightSet v).filter fun x => f v x = c := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨f v x, ?_, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
      simp only [lightSet, Finset.mem_filter] at hx
      exact Finset.mem_image.2 ⟨x, hx.1, rfl⟩
    have hfiber : ∀ c ∈ U.image (f v), ((lightSet v).filter fun x => f v x = c).card ≤ 3 := by
      intro c _hc
      rcases Finset.eq_empty_or_nonempty ((lightSet v).filter fun x => f v x = c) with
        he | ⟨x₀, hx₀⟩
      · rw [he, Finset.card_empty]
        omega
      · simp only [lightSet, Finset.mem_filter] at hx₀
        have hsub : ((lightSet v).filter fun x => f v x = c) ⊆
            (U.filter fun y => f v y = f v x₀) := by
          intro y hy
          simp only [lightSet, Finset.mem_filter] at hy ⊢
          exact ⟨hy.1.1, hy.2.trans hx₀.2.symm⟩
        have hle : ((lightSet v).filter fun x => f v x = c).card ≤
            (U.filter fun y => f v y = f v x₀).card := Finset.card_le_card hsub
        have hlt : ¬ 4 ≤ (U.filter fun y => f v y = f v x₀).card := hx₀.1.2
        omega
    have hlight : (lightSet v).card ≤ 3 * L := by
      calc
        (lightSet v).card
          ≤ ((U.image (f v)).biUnion fun c => (lightSet v).filter fun x => f v x = c).card :=
            Finset.card_le_card hsub_biUnion
        _ ≤ ∑ c ∈ U.image (f v), ((lightSet v).filter fun x => f v x = c).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ U.image (f v), 3 := Finset.sum_le_sum hfiber
        _ = (U.image (f v)).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * 3 := Nat.mul_le_mul_right 3 (few v hv)
        _ = 3 * L := by ring
    omega
  have hsumD : D.card * U.card ≤ 2 * ∑ v ∈ D, (heavySet v).card := by
    calc
      D.card * U.card = ∑ _v ∈ D, U.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ D, 2 * (heavySet v).card := Finset.sum_le_sum hheavy_v
      _ = 2 * ∑ v ∈ D, (heavySet v).card := by rw [Finset.mul_sum]
  have hswap : ∑ v ∈ D, (heavySet v).card = ∑ x ∈ U, (heavyDir x).card := by
    simp_rw [heavySet, heavyDir, Finset.card_filter]
    exact Finset.sum_comm
  have hbad_x : ∀ x ∈ U, 3 * (heavyDir x).card ≤ (bad x).card := by
    intro x hx
    let fiber (v : V) : Finset X := (U.filter fun y => f v y = f v x).erase x
    have hsub_bad : (heavyDir x).biUnion fiber ⊆ bad x := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨v, hv, hyf⟩
      simp only [heavyDir, Finset.mem_filter] at hv
      simp only [fiber, Finset.mem_erase, Finset.mem_filter] at hyf
      exact heavy v hv.1 x hx hv.2 y hyf.2.1 (Ne.symm hyf.1) hyf.2.2
    have hpw : (heavyDir x : Set V).PairwiseDisjoint fiber := by
      intro v hv w hw hvw
      refine Finset.disjoint_left.2 fun y hyv hyw => ?_
      simp only [Finset.mem_coe, heavyDir, Finset.mem_filter] at hv hw
      simp only [fiber, Finset.mem_erase, Finset.mem_filter] at hyv hyw
      exact hvw (sep x hx y hyv.2.1 (Ne.symm hyv.1) v hv.1 w hw.1 hyv.2.2.symm hyw.2.2.symm)
    have hcard_fiber : ∀ v ∈ heavyDir x, 3 ≤ (fiber v).card := by
      intro v hv
      simp only [heavyDir, Finset.mem_filter] at hv
      have hx_mem : x ∈ U.filter fun y => f v y = f v x :=
        Finset.mem_filter.2 ⟨hx, rfl⟩
      have herase : (fiber v).card + 1 = (U.filter fun y => f v y = f v x).card :=
        Finset.card_erase_add_one hx_mem
      omega
    calc
      3 * (heavyDir x).card = (heavyDir x).card * 3 := by ring
      _ = ∑ _v ∈ heavyDir x, 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ heavyDir x, (fiber v).card := Finset.sum_le_sum hcard_fiber
      _ = ((heavyDir x).biUnion fiber).card := (Finset.card_biUnion hpw).symm
      _ ≤ (bad x).card := Finset.card_le_card hsub_bad
  have hsumU : 3 * ∑ x ∈ U, (heavyDir x).card ≤ ∑ x ∈ U, (bad x).card := by
    calc
      3 * ∑ x ∈ U, (heavyDir x).card = ∑ x ∈ U, 3 * (heavyDir x).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ U, (bad x).card := Finset.sum_le_sum hbad_x
  calc
    3 * U.card * D.card = 3 * (D.card * U.card) := by ring
    _ ≤ 3 * (2 * ∑ v ∈ D, (heavySet v).card) := Nat.mul_le_mul_left 3 hsumD
    _ = 2 * (3 * ∑ x ∈ U, (heavyDir x).card) := by rw [hswap]; ring
    _ ≤ 2 * ∑ x ∈ U, (bad x).card := Nat.mul_le_mul_left 2 hsumU

/-- Choose floor(M / (16K)) above 32K. Then R ≥ 2, so M ≤ 24KR. -/
theorem grid_arithmetic {M K W : ℕ} (hk : 0 < K)
    (charge : ∀ R : ℕ, 6 * (2 * K * R + 1) ≤ M → 3 * M * R ^ 2 ≤ 8 * W) :
    M ^ 3 ≤ 1536 * K ^ 2 * (M + W) := by
  by_cases hM : M < 32 * K
  · have hM2 := Nat.pow_le_pow_left hM.le 2
    rw [mul_pow] at hM2
    rw [pow_succ]
    exact Nat.mul_le_mul (hM2.trans (Nat.mul_le_mul_right _ (by decide))) (Nat.le_add_right _ _)
  let R := M / (16 * K)
  have pos : 0 < 16 * K := by omega
  have dm : 16 * K * R + M % (16 * K) = M := Nat.div_add_mod M _
  have rem := Nat.mod_lt M pos
  have hr : 2 ≤ R := (Nat.le_div_iff_mul_le pos).2 (by omega)
  have hr' := Nat.mul_le_mul_left K hr
  have hW : 3 * M * R ^ 2 ≤ 8 * W := charge R (by
    rw [mul_assoc] at dm
    rw [mul_assoc]
    omega)
  have hMR : M ≤ 24 * K * R := by
    rw [mul_assoc] at dm ⊢
    omega
  calc
    M ^ 3 = M * M^2 := by ring
    _ ≤ M * (24 * K * R)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMR 2)
    _ = 192 * K^2 * (3 * M * R^2) := by ring
    _ ≤ 192 * K^2 * (8 * W) := Nat.mul_le_mul_left _ hW
    _ = 1536 * K^2 * W := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

#print axioms direction_charge
#print axioms grid_arithmetic
end

end Orchard.Grid
