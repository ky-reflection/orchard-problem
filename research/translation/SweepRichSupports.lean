import research.translation.SweepIncidence
import research.translation.Phase7Traces

/-!
# Rich-Support Bound for 9-DOF Cubic/Quadratic Families (Phase 7.2A)

Solves the balanced sweep incidence inequality in pure `ℕ` arithmetic via
`Nat.find` with zero uncontrolled error terms, yielding:
- `rich_supports_bound`:
  `F.card * r ^ 17 ≤ (sweepC1Base * max C_loc 1) * S.card ^ 9 + (sweepC2Base * max C_loc 1) * S.card * r ^ 16`
- `rich_supports_bound_two`: specialization at `C_loc = 2`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Base leading constant `448 ^ 9 * 85536 ^ 8` for the `n ^ 9 / r ^ 17` term. -/
def sweepC1Base : ℕ := 448 ^ 9 * 85536 ^ 8

/-- Base secondary constant `⌈18 * 111 ^ 9 / 42768⌉` for the `n / r` term. -/
def sweepC2Base : ℕ := 1076614867166036

/-- Large-support regime (`18 * S.card ≤ r ^ 2`): Cauchy–Schwarz via `support_large_card_le`. -/
theorem rich_supports_large_r {S : Finset Point} {F : Finset (Finset Point)} {r : ℕ}
    (hf : ∀ X ∈ F, Support S X ∧ r ≤ X.card) (hbig : 18 * S.card ≤ r ^ 2) :
    F.card * r ^ 17 ≤ 2 * S.card * r ^ 16 := by
  have h := support_large_card_le hf hbig
  calc
    F.card * r ^ 17 = r * F.card * r ^ 16 := by ring
    _ ≤ (2 * S.card) * r ^ 16 := Nat.mul_le_mul_right _ h
    _ = 2 * S.card * r ^ 16 := by ring

private theorem choose_le_pow_self (n m : ℕ) : n.choose m ≤ n ^ m := by
  calc
    n.choose m ≤ m.factorial * n.choose m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
    _ = n.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
    _ ≤ n ^ m := Nat.descFactorial_le_pow n m

/-- Global cardinality bound `F.card ≤ 10 * max C_loc 1 * S.card ^ 9` for any
family of nonempty supports (`1 ≤ X.card`), used in the small-`r` regime. -/
theorem rich_supports_card_le_n9 {S : Finset Point} {F : Finset (Finset Point)} {C_loc : ℕ}
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9)
    (hf : ∀ X ∈ F, Support S X ∧ 1 ≤ X.card) (hn : 1 ≤ S.card) :
    F.card ≤ 10 * max C_loc 1 * S.card ^ 9 := by
  let Flo := F.filter fun X => X.card ≤ 9
  let Fhi := F.filter fun X => ¬ X.card ≤ 9
  have hsplit : Flo.card + Fhi.card = F.card :=
    card_filter_add_card_filter_not (fun X : Finset Point => X.card ≤ 9)
  have hhi : Fhi.card ≤ C_loc * S.card ^ 9 := by
    have hloc_hi := hloc Fhi (filter_subset _ _) S
    have h10 : 10 * Fhi.card ≤ ∑ X ∈ Fhi, (X ∩ S).card := by
      calc
        10 * Fhi.card = ∑ _X ∈ Fhi, 10 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ X ∈ Fhi, (X ∩ S).card := by
            refine sum_le_sum fun X hX => ?_
            obtain ⟨hXF, hgt⟩ := mem_filter.mp hX
            rw [inter_eq_left.mpr (hf X hXF).1.sub]
            omega
    omega
  have hlo : Flo.card ≤ 9 * S.card ^ 9 := by
    have hsub : Flo ⊆ (range 9).biUnion fun k => S.powersetCard (k + 1) := by
      intro X hX
      obtain ⟨hXF, hle9⟩ := mem_filter.mp hX
      obtain ⟨hsupp, hge1⟩ := hf X hXF
      refine mem_biUnion.mpr ⟨X.card - 1, mem_range.mpr (by omega), ?_⟩
      exact mem_powersetCard.mpr ⟨hsupp.sub, by omega⟩
    calc
      Flo.card ≤ ((range 9).biUnion fun k => S.powersetCard (k + 1)).card := card_le_card hsub
      _ ≤ ∑ k ∈ range 9, (S.powersetCard (k + 1)).card := card_biUnion_le
      _ = ∑ k ∈ range 9, S.card.choose (k + 1) :=
          sum_congr rfl fun _ _ => card_powersetCard _ _
      _ ≤ ∑ k ∈ range 9, S.card ^ (k + 1) :=
          sum_le_sum fun k _ => choose_le_pow_self S.card (k + 1)
      _ ≤ ∑ _k ∈ range 9, S.card ^ 9 :=
          sum_le_sum fun k hk => Nat.pow_le_pow_right hn (by have := mem_range.mp hk; omega)
      _ = 9 * S.card ^ 9 := by rw [sum_const, card_range, smul_eq_mul]
  have hA1 : 1 ≤ max C_loc 1 := le_max_right C_loc 1
  have hCA : C_loc ≤ max C_loc 1 := le_max_left C_loc 1
  have h9C : 9 + C_loc ≤ 10 * max C_loc 1 := by omega
  calc
    F.card = Flo.card + Fhi.card := hsplit.symm
    _ ≤ 9 * S.card ^ 9 + C_loc * S.card ^ 9 := Nat.add_le_add hlo hhi
    _ = (9 + C_loc) * S.card ^ 9 := by ring
    _ ≤ (10 * max C_loc 1) * S.card ^ 9 := Nat.mul_le_mul_right _ h9C

/-- Master 9-DOF rich-supports bound in pure `ℕ`, covering all `S, F, C_loc`, and `r ≥ 1`. -/
theorem rich_supports_bound {S : Finset Point} {F : Finset (Finset Point)} {C_loc r : ℕ}
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9)
    (hf : ∀ X ∈ F, Support S X ∧ r ≤ X.card) (hr : 1 ≤ r) :
    F.card * r ^ 17 ≤ (sweepC1Base * max C_loc 1) * S.card ^ 9 +
      (sweepC2Base * max C_loc 1) * S.card * r ^ 16 := by
  let A := max C_loc 1
  have hA1 : 1 ≤ A := le_max_right C_loc 1
  -- Case 1: degenerate (`F = ∅` or `S = ∅`).
  by_cases hm0 : F.card = 0
  · rw [hm0, zero_mul]
    exact Nat.zero_le _
  have hm1 : 1 ≤ F.card := Nat.pos_of_ne_zero hm0
  have hn1 : 1 ≤ S.card := by
    obtain ⟨X, hX⟩ := card_pos.mp hm1
    have hXsub : X ⊆ S := (hf X hX).1.sub
    have hXcard : 1 ≤ X.card := hr.trans (hf X hX).2
    exact hXcard.trans (card_le_card hXsub)
  -- Case 2: large `r` (`18 * S.card ≤ r ^ 2`).
  by_cases hbig : 18 * S.card ≤ r ^ 2
  · have hlg := rich_supports_large_r hf hbig
    have h2 : 2 ≤ sweepC2Base * A := by
      have : 2 ≤ sweepC2Base := by norm_num [sweepC2Base]
      calc
        2 ≤ sweepC2Base := this
        _ = sweepC2Base * 1 := (Nat.mul_one _).symm
        _ ≤ sweepC2Base * A := Nat.mul_le_mul_left _ hA1
    refine hlg.trans (le_trans ?_ (Nat.le_add_left _ _))
    exact Nat.mul_le_mul_right (r ^ 16) (Nat.mul_le_mul_right S.card h2)
  have hbig' : r ^ 2 < 18 * S.card := Nat.lt_of_not_ge hbig
  -- Case 3: small `r` (`r < 4378`).
  by_cases hsmall : r < 4378
  · have hcard := rich_supports_card_le_n9 hloc (fun X hX => ⟨(hf X hX).1, hr.trans (hf X hX).2⟩) hn1
    have hr17 : r ^ 17 ≤ 4377 ^ 17 := Nat.pow_le_pow_left (by omega) 17
    have hnum : 10 * 4377 ^ 17 ≤ sweepC1Base := by norm_num [sweepC1Base]
    refine le_trans ?_ (Nat.le_add_right _ _)
    calc
      F.card * r ^ 17 ≤ (10 * A * S.card ^ 9) * 4377 ^ 17 := Nat.mul_le_mul hcard hr17
      _ = (10 * 4377 ^ 17) * A * S.card ^ 9 := by ring
      _ ≤ sweepC1Base * A * S.card ^ 9 :=
          Nat.mul_le_mul_right (S.card ^ 9) (Nat.mul_le_mul_right A hnum)
  -- Case 4: sweep regime (`r ^ 2 < 18 * S.card` and `4378 ≤ r`).
  have hr4378 : 4378 ≤ r := by omega
  let m := F.card
  let n := S.card
  let I := ∑ X ∈ F, X.card
  have hmrI : m * r ≤ I := by
    calc
      m * r = ∑ _X ∈ F, r := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ X ∈ F, X.card := sum_le_sum fun X hX => (hf X hX).2
  have hex : ∃ g : ℕ, 42768 * m ≤ A * g ^ 9 * r := by
    refine ⟨42768 * m + 1, ?_⟩
    have hg1 : 42768 * m + 1 ≤ (42768 * m + 1) ^ 9 :=
      Nat.le_self_pow (by decide : 9 ≠ 0) _
    have hAr : 1 ≤ A * r := Nat.mul_pos hA1 hr
    calc
      42768 * m ≤ 42768 * m + 1 := Nat.le_succ _
      _ ≤ (42768 * m + 1) ^ 9 := hg1
      _ = (42768 * m + 1) ^ 9 * 1 := (Nat.mul_one _).symm
      _ ≤ (42768 * m + 1) ^ 9 * (A * r) := Nat.mul_le_mul_left _ hAr
      _ = A * (42768 * m + 1) ^ 9 * r := by ring
  let g := Nat.find hex
  have hg_sat : 42768 * m ≤ A * g ^ 9 * r := Nat.find_spec hex
  have hg_min : ∀ k < g, A * k ^ 9 * r < 42768 * m := fun k hk =>
    lt_of_not_ge (Nat.find_min hex hk)
  -- Subcase 4a: `g < 112` (`g ≤ 111`).
  by_cases hg112 : g < 112
  · have hg111 : g ^ 9 ≤ 111 ^ 9 := Nat.pow_le_pow_left (by omega) 9
    have hnum : 18 * 111 ^ 9 ≤ 42768 * sweepC2Base := by norm_num [sweepC2Base]
    have hmul : 42768 * (m * r ^ 17) ≤ 42768 * (sweepC2Base * A * n * r ^ 16) := by
      calc
        42768 * (m * r ^ 17) = (42768 * m) * r ^ 17 := by ring
        _ ≤ (A * g ^ 9 * r) * r ^ 17 := Nat.mul_le_mul_right _ hg_sat
        _ ≤ (A * 111 ^ 9 * r) * r ^ 17 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left A hg111))
        _ = 111 ^ 9 * A * r ^ 2 * r ^ 16 := by ring
        _ ≤ 111 ^ 9 * A * (18 * n) * r ^ 16 :=
            Nat.mul_le_mul_right (r ^ 16) (Nat.mul_le_mul_left _ hbig'.le)
        _ = (18 * 111 ^ 9) * (A * n * r ^ 16) := by ring
        _ ≤ (42768 * sweepC2Base) * (A * n * r ^ 16) := Nat.mul_le_mul_right _ hnum
        _ = 42768 * (sweepC2Base * A * n * r ^ 16) := by ring
    have hle := Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 42768)
    exact hle.trans (Nat.le_add_left _ _)
  -- Subcase 4b: `112 ≤ g`.
  have hg_ge : 112 ≤ g := by omega
  have hg_up : A * g ^ 9 * r ≤ 85536 * m := by
    have hprev : A * (g - 1) ^ 9 * r ≤ 42768 * m :=
      (hg_min (g - 1) (by omega)).le
    have hlin : 111 * g ≤ 112 * (g - 1) := by omega
    have hpow_ratio : 112 ^ 9 ≤ 2 * 111 ^ 9 := by norm_num
    have hpow_g : g ^ 9 ≤ 2 * (g - 1) ^ 9 := by
      have hmul : 111 ^ 9 * g ^ 9 ≤ 111 ^ 9 * (2 * (g - 1) ^ 9) := by
        calc
          111 ^ 9 * g ^ 9 = (111 * g) ^ 9 := by ring
          _ ≤ (112 * (g - 1)) ^ 9 := Nat.pow_le_pow_left hlin 9
          _ = 112 ^ 9 * (g - 1) ^ 9 := by ring
          _ ≤ (2 * 111 ^ 9) * (g - 1) ^ 9 := Nat.mul_le_mul_right _ hpow_ratio
          _ = 111 ^ 9 * (2 * (g - 1) ^ 9) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc
      A * g ^ 9 * r ≤ A * (2 * (g - 1) ^ 9) * r :=
          Nat.mul_le_mul_right r (Nat.mul_le_mul_left A hpow_g)
      _ = 2 * (A * (g - 1) ^ 9 * r) := by ring
      _ ≤ 2 * (42768 * m) := Nat.mul_le_mul_left 2 hprev
      _ = 85536 * m := by ring
  have hbal := sweep_incidence_balanced (fun X hX => (hf X hX).1) (by omega : 1 ≤ g) hloc
  have h8 : 8 * (A * g ^ 9 * I) ≤
      448 * A ^ 2 * n * g ^ 17 + 224 * A * g ^ 8 * I +
      224 * A ^ 2 * g ^ 18 + 432 * A * g ^ 9 * m + 85536 * m ^ 2 := by
    calc
      8 * (A * g ^ 9 * I)
          ≤ 8 * (56 * A ^ 2 * n * g ^ 17 + 28 * A * g ^ 8 * I +
              28 * A ^ 2 * g ^ 18 + 54 * A * g ^ 9 * m + 10692 * m ^ 2) :=
            Nat.mul_le_mul_left 8 hbal
      _ = 448 * A ^ 2 * n * g ^ 17 + 224 * A * g ^ 8 * I +
            224 * A ^ 2 * g ^ 18 + 432 * A * g ^ 9 * m + 85536 * m ^ 2 := by ring
  have ht1 : 224 * A * g ^ 8 * I ≤ 2 * (A * g ^ 9 * I) := by
    have h224 : 224 ≤ 2 * g := by omega
    calc
      224 * A * g ^ 8 * I = 224 * (A * g ^ 8 * I) := by ring
      _ ≤ (2 * g) * (A * g ^ 8 * I) := Nat.mul_le_mul_right _ h224
      _ = 2 * (A * g ^ 9 * I) := by ring
  have ht2 : 432 * A * g ^ 9 * m ≤ 2 * (A * g ^ 9 * I) := by
    have h216 : 216 * m ≤ I :=
      (Nat.mul_le_mul_right m (by omega : 216 ≤ r)).trans (by rw [Nat.mul_comm]; exact hmrI)
    calc
      432 * A * g ^ 9 * m = 2 * (A * g ^ 9) * (216 * m) := by ring
      _ ≤ 2 * (A * g ^ 9) * I := Nat.mul_le_mul_left _ h216
      _ = 2 * (A * g ^ 9 * I) := by ring
  have ht3 : 85536 * m ^ 2 ≤ 2 * (A * g ^ 9 * I) := by
    calc
      85536 * m ^ 2 = 2 * (42768 * m) * m := by ring
      _ ≤ 2 * (A * g ^ 9 * r) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hg_sat)
      _ = 2 * (A * g ^ 9) * (m * r) := by ring
      _ ≤ 2 * (A * g ^ 9) * I := Nat.mul_le_mul_left _ hmrI
      _ = 2 * (A * g ^ 9 * I) := by ring
  have ht4 : 224 * A ^ 2 * g ^ 18 ≤ A * g ^ 9 * I := by
    have h224_le_I : 224 * A * g ^ 9 ≤ I := by
      have hsq : 224 * 85536 ≤ r ^ 2 := by
        have hnum : 224 * 85536 ≤ 4378 ^ 2 := by norm_num
        exact hnum.trans (Nat.pow_le_pow_left hr4378 2)
      have hmul : (224 * A * g ^ 9) * r ≤ I * r := by
        calc
          (224 * A * g ^ 9) * r = 224 * (A * g ^ 9 * r) := by ring
          _ ≤ 224 * (85536 * m) := Nat.mul_le_mul_left 224 hg_up
          _ = (224 * 85536) * m := by ring
          _ ≤ r ^ 2 * m := Nat.mul_le_mul_right m hsq
          _ = (m * r) * r := by ring
          _ ≤ I * r := Nat.mul_le_mul_right r hmrI
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    calc
      224 * A ^ 2 * g ^ 18 = (A * g ^ 9) * (224 * A * g ^ 9) := by ring
      _ ≤ (A * g ^ 9) * I := Nat.mul_le_mul_left _ h224_le_I
      _ = A * g ^ 9 * I := by ring
  have hmain : A * g ^ 9 * I ≤ 448 * A ^ 2 * n * g ^ 17 := by omega
  have hI_le : I ≤ 448 * A * n * g ^ 8 := by
    have hpos : 0 < A * g ^ 9 := Nat.mul_pos (by omega) (pow_pos (by omega) 9)
    have hmain' : (A * g ^ 9) * I ≤ (A * g ^ 9) * (448 * A * n * g ^ 8) := by
      calc
        (A * g ^ 9) * I = A * g ^ 9 * I := by ring
        _ ≤ 448 * A ^ 2 * n * g ^ 17 := hmain
        _ = (A * g ^ 9) * (448 * A * n * g ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmain' hpos
  have hmr_le : m * r ≤ 448 * A * n * g ^ 8 := hmrI.trans hI_le
  have hpow9 : (m * r) ^ 9 ≤ (448 * A * n * g ^ 8) ^ 9 := Nat.pow_le_pow_left hmr_le 9
  have hpos_cancel : 0 < A ^ 8 * m ^ 8 :=
    Nat.mul_pos (pow_pos (by omega) 8) (pow_pos hm1 8)
  have hfinal_mul : (A ^ 8 * m ^ 8) * (m * r ^ 17) ≤
      (A ^ 8 * m ^ 8) * ((sweepC1Base * A) * n ^ 9) := by
    calc
      (A ^ 8 * m ^ 8) * (m * r ^ 17) = (A * r) ^ 8 * (m * r) ^ 9 := by ring
      _ ≤ (A * r) ^ 8 * (448 * A * n * g ^ 8) ^ 9 := Nat.mul_le_mul_left _ hpow9
      _ = 448 ^ 9 * A ^ 9 * n ^ 9 * (A * g ^ 9 * r) ^ 8 := by ring
      _ ≤ 448 ^ 9 * A ^ 9 * n ^ 9 * (85536 * m) ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg_up 8)
      _ = (A ^ 8 * m ^ 8) * ((sweepC1Base * A) * n ^ 9) := by dsimp [sweepC1Base]; ring
  have hfinal := Nat.le_of_mul_le_mul_left hfinal_mul hpos_cancel
  exact hfinal.trans (Nat.le_add_right _ _)

/-- Specialization of `rich_supports_bound` at `C_loc = 2` (matching `block_bound_nine_two`). -/
theorem rich_supports_bound_two {S : Finset Point} {F : Finset (Finset Point)} {r : ℕ}
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + 2 * B.card ^ 9)
    (hf : ∀ X ∈ F, Support S X ∧ r ≤ X.card) (hr : 1 ≤ r) :
    F.card * r ^ 17 ≤ (2 * sweepC1Base) * S.card ^ 9 +
      (2 * sweepC2Base) * S.card * r ^ 16 := by
  have h := rich_supports_bound hloc hf hr
  have hmax : max (2 : ℕ) 1 = 2 := by decide
  rw [hmax, Nat.mul_comm sweepC1Base 2, Nat.mul_comm sweepC2Base 2] at h
  exact h

#print axioms rich_supports_large_r
#print axioms rich_supports_card_le_n9
#print axioms rich_supports_bound
#print axioms rich_supports_bound_two

end Orchard.RealRows.TheoremC
