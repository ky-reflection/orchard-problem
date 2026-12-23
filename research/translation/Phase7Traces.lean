import research.translation.CIncidence
import research.translation.Phase7Filter

/-!
# `RichPairAt` Trace Union, Large-Support Cauchy–Schwarz, and Dyadic Summation (Phase 7.2A)

Provides:
1. `tracesAt S lo hi` and `pair_union_at` bounding `Grid.mass S S (RichPairAt S lo hi)`.
2. `support_large_card_le`: pure-`ℕ` Cauchy–Schwarz bound `r * F.card ≤ 2 * S.card`
   whenever `18 * S.card ≤ r ^ 2` and every `X ∈ F` satisfies `Support S X ∧ r ≤ X.card`.
3. `dyadic_pair_sum_bound`: division-free pure-`ℕ` dyadic layer summation with
   zero `log n` loss.
4. `richPairAt_mass_of_slice_bound`: combined bridge from dyadic slice bounds to
   `Grid.mass S S (RichPairAt S lo hi)`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Supports of `S` with cardinality in `[lo, hi]`. -/
def tracesAt (S : Finset Point) (lo hi : ℕ) : Finset (Finset Point) :=
  S.powerset.filter fun X => Support S X ∧ lo ≤ X.card ∧ X.card ≤ hi

/-- Upper bound on ordered-pair mass of `RichPairAt S lo hi` by squared trace sizes. -/
theorem pair_union_at (S : Finset Point) (lo hi : ℕ) :
    Grid.mass S S (RichPairAt S lo hi) ≤ ∑ X ∈ tracesAt S lo hi, X.card * X.card := by
  rw [Grid.rowCount]
  have row (x) (_ : x ∈ S) : (S.filter (RichPairAt S lo hi x)).card ≤
      ∑ X ∈ tracesAt S lo hi, if x ∈ X then X.card else 0 := by
    let U := fun X : Finset Point => if x ∈ X then X else ∅
    have sub : S.filter (RichPairAt S lo hi x) ⊆ (tracesAt S lo hi).biUnion U := by
      intro y hy
      obtain ⟨_, X, h, h1, h2, hx, hy⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_powerset.mpr h.sub, h, h1, h2⟩,
        by simpa only [U, ite_eq_left hx] using hy⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    refine sum_le_sum fun X _ => ?_
    unfold U
    split <;> simp
  apply (sum_le_sum row).trans
  rw [sum_comm]
  apply sum_le_sum
  intro X h
  have hs := (mem_filter.mp h).2.1.sub
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, smul_eq_mul]

/-- Pure-`ℕ` Cauchy–Schwarz bound for large supports:
if every `X ∈ F` satisfies `Support S X` and `r ≤ X.card`, and `18 * S.card ≤ r ^ 2`,
then `r * F.card ≤ 2 * S.card`. -/
theorem support_large_card_le {S : Finset Point} {F : Finset (Finset Point)} {r : ℕ}
    (hf : ∀ X ∈ F, Support S X ∧ r ≤ X.card) (hbig : 18 * S.card ≤ r ^ 2) :
    r * F.card ≤ 2 * S.card := by
  by_cases hzero : r * F.card = 0
  · rw [hzero]
    exact Nat.zero_le _
  have hpos : 0 < r * F.card := Nat.pos_of_ne_zero hzero
  let f : Finset Point → Finset Point := fun X =>
    if h : r ≤ X.card then Classical.choose (exists_subset_card_eq h) else ∅
  have hf_sub : ∀ {X}, X ∈ F → f X ⊆ X := by
    intro X hX
    have hr : r ≤ X.card := (hf X hX).2
    simp only [f, dite_eq_left hr]
    exact (Classical.choose_spec (exists_subset_card_eq hr)).1
  have hf_card : ∀ {X}, X ∈ F → (f X).card = r := by
    intro X hX
    have hr : r ≤ X.card := (hf X hX).2
    simp only [f, dite_eq_left hr]
    exact (Classical.choose_spec (exists_subset_card_eq hr)).2
  let d : Point → ℕ := fun p => (F.filter fun X => p ∈ f X).card
  have hsum_d : ∑ p ∈ S, d p = F.card * r := by
    simp only [d, card_filter]
    rw [sum_comm]
    calc
      ∑ X ∈ F, ∑ p ∈ S, (if p ∈ f X then 1 else 0)
          = ∑ X ∈ F, (S.filter fun p => p ∈ f X).card := by simp only [card_filter]
      _ = ∑ X ∈ F, (f X).card := by
            refine sum_congr rfl fun X hX => ?_
            rw [filter_mem_eq_inter, inter_eq_right.mpr ((hf_sub hX).trans (hf X hX).1.sub)]
      _ = ∑ _X ∈ F, r := sum_congr rfl fun X hX => hf_card hX
      _ = F.card * r := by rw [sum_const, smul_eq_mul]
  have hcs : (F.card * r) ^ 2 ≤ S.card * ∑ p ∈ S, d p ^ 2 := by
    have hcsZ := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℤ)) (fun p => (d p : ℤ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcsZ
    have hcsN : (∑ p ∈ S, d p) ^ 2 ≤ S.card * ∑ p ∈ S, d p ^ 2 := by
      exact_mod_cast hcsZ
    rwa [hsum_d] at hcsN
  have hsum_d2 : ∑ p ∈ S, d p ^ 2 = ∑ X ∈ F, ∑ Y ∈ F, (f X ∩ f Y).card := by
    calc
      ∑ p ∈ S, d p ^ 2
          = ∑ p ∈ S, (F.filter fun X => p ∈ f X).card * (F.filter fun Y => p ∈ f Y).card :=
            sum_congr rfl fun p _ => by rw [sq]
      _ = ∑ p ∈ S, ∑ X ∈ F, ∑ Y ∈ F,
            (if p ∈ f X then 1 else 0) * (if p ∈ f Y then 1 else 0) := by
            refine sum_congr rfl fun p _ => ?_
            simp only [card_filter, mul_sum, sum_mul]
            rw [sum_comm]
      _ = ∑ X ∈ F, ∑ Y ∈ F, ∑ p ∈ S, (if p ∈ f X ∩ f Y then 1 else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun X _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun Y _ => ?_
            refine sum_congr rfl fun p _ => ?_
            by_cases hx : p ∈ f X <;> by_cases hy : p ∈ f Y <;> simp [hx, hy]
      _ = ∑ X ∈ F, ∑ Y ∈ F, (f X ∩ f Y).card := by
            refine sum_congr rfl fun X hX => sum_congr rfl fun Y _ => ?_
            rw [← card_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (inter_subset_left.trans ((hf_sub hX).trans (hf X hX).1.sub))]
  have hpair_le : ∀ X ∈ F, ∀ Y ∈ F, (f X ∩ f Y).card ≤ (if X = Y then r else 0) + 9 := by
    intro X hX Y hY
    by_cases hXY : X = Y
    · subst hXY
      rw [ite_eq_left rfl, inter_self, hf_card hX]
      omega
    · rw [ite_eq_right hXY, zero_add]
      exact (card_le_card (inter_subset_inter (hf_sub hX) (hf_sub hY))).trans
        ((hf X hX).1.nine (hf Y hY).1 hXY)
  have hsum_d2_le : ∑ p ∈ S, d p ^ 2 ≤ F.card * r + 9 * F.card ^ 2 := by
    rw [hsum_d2]
    calc
      ∑ X ∈ F, ∑ Y ∈ F, (f X ∩ f Y).card
          ≤ ∑ X ∈ F, ∑ Y ∈ F, ((if X = Y then r else 0) + 9) :=
            sum_le_sum fun X hX => sum_le_sum fun Y hY => hpair_le X hX Y hY
      _ = ∑ X ∈ F, ((∑ Y ∈ F, if X = Y then r else 0) + ∑ _Y ∈ F, 9) := by
            refine sum_congr rfl fun X _ => sum_add_distrib
      _ = ∑ X ∈ F, (r + F.card * 9) := by
            refine sum_congr rfl fun X hX => ?_
            rw [sum_ite_eq F X (fun _ => r), ite_eq_left hX, sum_const, smul_eq_mul]
      _ = F.card * (r + F.card * 9) := by rw [sum_const, smul_eq_mul]
      _ = F.card * r + 9 * F.card ^ 2 := by ring
  have hmain : (F.card * r) ^ 2 ≤ S.card * (F.card * r + 9 * F.card ^ 2) :=
    hcs.trans (Nat.mul_le_mul_left S.card hsum_d2_le)
  have hmul : (r * F.card) * (r * F.card) ≤ (2 * S.card) * (r * F.card) := by
    have h1 : 18 * S.card * F.card ^ 2 ≤ r ^ 2 * F.card ^ 2 :=
      Nat.mul_le_mul_right (F.card ^ 2) hbig
    nlinarith only [hmain, h1]
  exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem geom_sum_le_two_mul_pow {M : ℕ} (hM : 2 ≤ M) (K : ℕ) :
    ∑ j ∈ range (K + 1), M ^ j ≤ 2 * M ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hstep : 2 * M ^ K ≤ M * M ^ K := Nat.mul_le_mul_right (M ^ K) hM
    rw [pow_succ']
    omega

private theorem geom_sum_rev_le_two_mul_pow {M : ℕ} (hM : 2 ≤ M) (K : ℕ) :
    ∑ k ∈ range (K + 1), M ^ (K - k) ≤ 2 * M ^ K := by
  have href : ∑ k ∈ range (K + 1), M ^ (K - k) = ∑ j ∈ range (K + 1), M ^ j := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j => M ^ j) (K + 1)
  rw [href]
  exact geom_sum_le_two_mul_pow hM K

/-- Pure-`ℕ` dyadic layer summation with zero `log n` loss. -/
theorem dyadic_pair_sum_bound {S : Finset Point} {F : Finset (Finset Point)}
    {lo hi C₁ C₂ : ℕ} (hlo : 1 ≤ lo) (hF : ∀ X ∈ F, lo ≤ X.card ∧ X.card ≤ hi)
    (hslice : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      (F.filter fun X => r ≤ X.card ∧ X.card < 2 * r).card * r ^ 17 ≤
        C₁ * S.card ^ 9 + C₂ * S.card * r ^ 16) :
    lo ^ 15 * (∑ X ∈ F, X.card ^ 2) ≤
      8 * C₁ * S.card ^ 9 + 16 * C₂ * S.card * hi * lo ^ 15 := by
  by_cases hEmpty : F = ∅
  · subst hEmpty
    simp
  obtain ⟨X₀, hX₀⟩ := nonempty_iff_ne_empty.mpr hEmpty
  have hlohi : lo ≤ hi := (hF X₀ hX₀).1.trans (hF X₀ hX₀).2
  let I := (range (hi + 1)).filter fun j => 2 ^ j * lo ≤ hi
  have h0I : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using hlohi⟩
  let K := I.max' ⟨0, h0I⟩
  have hK_le : 2 ^ K * lo ≤ hi := (mem_filter.mp (max'_mem I ⟨0, h0I⟩)).2
  have hK_lt : hi < 2 ^ (K + 1) * lo := by
    by_contra! hge
    have hlt_pow : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
    have hle_mul : 2 ^ (K + 1) ≤ 2 ^ (K + 1) * lo := Nat.le_mul_of_pos_right _ (by omega)
    have hmem : K + 1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), hge⟩
    exact Nat.not_succ_le_self K (le_max' I (K + 1) hmem)
  let r : ℕ → ℕ := fun k => 2 ^ k * lo
  let slice : ℕ → Finset (Finset Point) := fun k =>
    F.filter fun X => r k ≤ X.card ∧ X.card < 2 * r k
  -- Every `X ∈ F` belongs to `slice k` for some `k ∈ range (K + 1)`.
  have hcover : F ⊆ (range (K + 1)).biUnion slice := by
    intro X hX
    obtain ⟨hXlo, hXhi⟩ := hF X hX
    let J := (range (K + 1)).filter fun j => r j ≤ X.card
    have h0J : 0 ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [r] using hXlo⟩
    let k := J.max' ⟨0, h0J⟩
    have hk_mem := mem_filter.mp (max'_mem J ⟨0, h0J⟩)
    have hk_range : k ∈ range (K + 1) := hk_mem.1
    have hk_le : r k ≤ X.card := hk_mem.2
    have hk_lt : X.card < 2 * r k := by
      by_contra! hge
      have hge' : r (k + 1) ≤ X.card := by
        have : r (k + 1) = 2 * r k := by dsimp [r]; ring
        omega
      have hk_le_K : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk_range)
      by_cases hkeq : k = K
      · rw [hkeq] at hge'
        have : r (K + 1) = 2 ^ (K + 1) * lo := rfl
        omega
      · have hmem : k + 1 ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), hge'⟩
        exact Nat.not_succ_le_self k (le_max' J (k + 1) hmem)
    exact mem_biUnion.mpr ⟨k, hk_range, mem_filter.mpr ⟨hX, hk_le, hk_lt⟩⟩
  have hsum_cover : ∑ X ∈ F, X.card ^ 2 ≤
      ∑ k ∈ range (K + 1), ∑ X ∈ slice k, X.card ^ 2 := by
    have hpt : ∀ X ∈ F, X.card ^ 2 ≤
        ∑ k ∈ range (K + 1), if X ∈ slice k then X.card ^ 2 else 0 := by
      intro X hX
      obtain ⟨k, hk, hXk⟩ := mem_biUnion.mp (hcover hX)
      have hsingle := Finset.single_le_sum (s := range (K + 1))
        (f := fun j => if X ∈ slice j then X.card ^ 2 else 0)
        (fun _ _ => Nat.zero_le _) hk
      simpa only [ite_eq_left hXk] using hsingle
    refine (sum_le_sum hpt).trans ?_
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun k _ => ?_)
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  -- Bound each dyadic slice after multiplying by `(2 ^ 15) ^ K`.
  let M : ℕ := 2 ^ 15
  have hM2 : 2 ≤ M := by norm_num [M]
  have hM_pos : 0 < M ^ K := pow_pos (by omega) K
  have hlayer (k : ℕ) (hk : k ∈ range (K + 1)) :
      M ^ K * (lo ^ 15 * ∑ X ∈ slice k, X.card ^ 2) ≤
        4 * C₁ * S.card ^ 9 * M ^ (K - k) +
          M ^ K * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15) := by
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hr_lo : lo ≤ r k := by
      simpa [r] using Nat.le_mul_of_pos_left lo (pow_pos (by decide : 0 < 2) k)
    have hr_hi : r k ≤ hi :=
      (Nat.mul_le_mul_right lo (Nat.pow_le_pow_right (by decide : 0 < 2) hkK)).trans hK_le
    have hcard_sq : ∑ X ∈ slice k, X.card ^ 2 ≤ (slice k).card * (4 * r k ^ 2) := by
      calc
        ∑ X ∈ slice k, X.card ^ 2
            ≤ ∑ _X ∈ slice k, (2 * r k) ^ 2 :=
              sum_le_sum fun X hX => Nat.pow_le_pow_left (Nat.le_of_lt (mem_filter.mp hX).2.2) 2
        _ = (slice k).card * (2 * r k) ^ 2 := by rw [sum_const, smul_eq_mul]
        _ = (slice k).card * (4 * r k ^ 2) := by ring
    have hsl := hslice (r k) hr_lo hr_hi
    have hpow_rk : r k ^ 15 = M ^ k * lo ^ 15 := by
      change (2 ^ k * lo) ^ 15 = (2 ^ 15) ^ k * lo ^ 15
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 15, pow_mul]
    have hpow_rk16 : r k ^ 16 = M ^ k * (2 ^ k * lo) * lo ^ 15 := by
      calc
        r k ^ 16 = r k * r k ^ 15 := by ring
        _ = (2 ^ k * lo) * (M ^ k * lo ^ 15) := by rw [hpow_rk]
        _ = M ^ k * (2 ^ k * lo) * lo ^ 15 := by ring
    have hstep1 : M ^ k * (lo ^ 15 * ∑ X ∈ slice k, X.card ^ 2) ≤
        4 * C₁ * S.card ^ 9 + M ^ k * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15) := by
      calc
        M ^ k * (lo ^ 15 * ∑ X ∈ slice k, X.card ^ 2)
            = r k ^ 15 * ∑ X ∈ slice k, X.card ^ 2 := by rw [hpow_rk, mul_assoc]
        _ ≤ r k ^ 15 * ((slice k).card * (4 * r k ^ 2)) :=
              Nat.mul_le_mul_left _ hcard_sq
        _ = 4 * ((slice k).card * r k ^ 17) := by ring
        _ ≤ 4 * (C₁ * S.card ^ 9 + C₂ * S.card * r k ^ 16) :=
              Nat.mul_le_mul_left 4 hsl
        _ = 4 * C₁ * S.card ^ 9 + 4 * C₂ * S.card * (M ^ k * (2 ^ k * lo) * lo ^ 15) := by
              rw [hpow_rk16]; ring
        _ = 4 * C₁ * S.card ^ 9 + M ^ k * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15) := by ring
    have hsplit : M ^ (K - k) * M ^ k = M ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hkK]
    calc
      M ^ K * (lo ^ 15 * ∑ X ∈ slice k, X.card ^ 2)
          = M ^ (K - k) * (M ^ k * (lo ^ 15 * ∑ X ∈ slice k, X.card ^ 2)) := by
            rw [← hsplit, mul_assoc]
      _ ≤ M ^ (K - k) * (4 * C₁ * S.card ^ 9 +
            M ^ k * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15)) :=
            Nat.mul_le_mul_left _ hstep1
      _ = 4 * C₁ * S.card ^ 9 * M ^ (K - k) +
            (M ^ (K - k) * M ^ k) * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15) := by ring
      _ = 4 * C₁ * S.card ^ 9 * M ^ (K - k) +
            M ^ K * (4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15) := by rw [hsplit]
  -- Sum the layer inequalities and cancel `M ^ K`.
  have hsum_layers := sum_le_sum hlayer
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_layers
  have hgeom1 : ∑ k ∈ range (K + 1), M ^ (K - k) ≤ 2 * M ^ K :=
    geom_sum_rev_le_two_mul_pow hM2 K
  have hgeom2 : ∑ k ∈ range (K + 1), 4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15 ≤
      8 * C₂ * S.card * hi * lo ^ 15 := by
    have hfactor : ∑ k ∈ range (K + 1), 4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15 =
        (4 * C₂ * S.card * lo ^ 15) * ((∑ k ∈ range (K + 1), 2 ^ k) * lo) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [hfactor]
    have h2K : (∑ k ∈ range (K + 1), 2 ^ k) * lo ≤ 2 * hi := by
      calc
        (∑ k ∈ range (K + 1), 2 ^ k) * lo
            ≤ (2 * 2 ^ K) * lo :=
              Nat.mul_le_mul_right lo (geom_sum_le_two_mul_pow (by decide : 2 ≤ 2) K)
        _ = 2 * (2 ^ K * lo) := by ring
        _ ≤ 2 * hi := Nat.mul_le_mul_left 2 hK_le
    calc
      (4 * C₂ * S.card * lo ^ 15) * ((∑ k ∈ range (K + 1), 2 ^ k) * lo)
          ≤ (4 * C₂ * S.card * lo ^ 15) * (2 * hi) := Nat.mul_le_mul_left _ h2K
      _ = 8 * C₂ * S.card * hi * lo ^ 15 := by ring
  have hmul : M ^ K * (lo ^ 15 * ∑ X ∈ F, X.card ^ 2) ≤
      M ^ K * (8 * C₁ * S.card ^ 9 + 16 * C₂ * S.card * hi * lo ^ 15) := by
    calc
      M ^ K * (lo ^ 15 * ∑ X ∈ F, X.card ^ 2)
          ≤ M ^ K * (lo ^ 15 * ∑ k ∈ range (K + 1), ∑ X ∈ slice k, X.card ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_cover)
      _ ≤ 4 * C₁ * S.card ^ 9 * ∑ k ∈ range (K + 1), M ^ (K - k) +
            M ^ K * ∑ k ∈ range (K + 1), 4 * C₂ * S.card * (2 ^ k * lo) * lo ^ 15 := hsum_layers
      _ ≤ 4 * C₁ * S.card ^ 9 * (2 * M ^ K) +
            M ^ K * (8 * C₂ * S.card * hi * lo ^ 15) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hgeom1) (Nat.mul_le_mul_left _ hgeom2)
      _ = M ^ K * (8 * C₁ * S.card ^ 9 + 8 * C₂ * S.card * hi * lo ^ 15) := by ring
      _ ≤ M ^ K * (8 * C₁ * S.card ^ 9 + 16 * C₂ * S.card * hi * lo ^ 15) := by
            refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
            have : 8 * (C₂ * S.card * hi * lo ^ 15) ≤ 16 * (C₂ * S.card * hi * lo ^ 15) :=
              Nat.mul_le_mul_right _ (by decide)
            linarith
  exact Nat.le_of_mul_le_mul_left hmul hM_pos

/-- Direct bridge from dyadic slice bounds on `tracesAt S lo hi` to
`Grid.mass S S (RichPairAt S lo hi)` with zero `log n` loss. -/
theorem richPairAt_mass_of_slice_bound {S : Finset Point} {lo hi C₁ C₂ : ℕ}
    (hlo : 1 ≤ lo)
    (hslice : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      ((tracesAt S lo hi).filter fun X => r ≤ X.card ∧ X.card < 2 * r).card * r ^ 17 ≤
        C₁ * S.card ^ 9 + C₂ * S.card * r ^ 16) :
    lo ^ 15 * Grid.mass S S (RichPairAt S lo hi) ≤
      8 * C₁ * S.card ^ 9 + 16 * C₂ * S.card * hi * lo ^ 15 := by
  have hpu : lo ^ 15 * Grid.mass S S (RichPairAt S lo hi) ≤
      lo ^ 15 * ∑ X ∈ tracesAt S lo hi, X.card ^ 2 := by
    have h := pair_union_at S lo hi
    simp_rw [← sq] at h
    exact Nat.mul_le_mul_left (lo ^ 15) h
  exact hpu.trans (dyadic_pair_sum_bound hlo
    (fun X hX => (mem_filter.mp hX).2.2) hslice)

#print axioms pair_union_at
#print axioms support_large_card_le
#print axioms dyadic_pair_sum_bound
#print axioms richPairAt_mass_of_slice_bound

end Orchard.RealRows.TheoremC
