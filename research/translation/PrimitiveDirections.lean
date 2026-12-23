import research.translation.Phase7Grid
/-! Positive primitive directions via a finite telescoping estimate in ℕ. -/
namespace Orchard.Grid

open Finset
open scoped Classical

noncomputable section

def primitiveDirs (R : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 R) ×ˢ (Icc 1 R)).filter fun v => Nat.Coprime v.1 v.2

private lemma div_sq_step (R n : ℕ) (hn : 1 ≤ n) :
    (R / (n + 1)) ^ 2 + R ^ 2 / (n + 1) ≤ R ^ 2 / n := by
  have hn0 : 0 < n := by omega
  rw [Nat.le_div_iff_mul_le hn0]
  have hq : R / (n + 1) * (n + 1) ≤ R := Nat.div_mul_le_self R (n + 1)
  have hm : R ^ 2 / (n + 1) * (n + 1) ≤ R ^ 2 := Nat.div_mul_le_self (R ^ 2) (n + 1)
  have h1 : R / (n + 1) * n ≤ R := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ n)) hq
  have h2 : (R / (n + 1) * (n + 1)) * (R / (n + 1) * n) ≤ R * R := Nat.mul_le_mul hq h1
  have h3 : (R ^ 2 / (n + 1) * (n + 1)) * n ≤ R ^ 2 * n := Nat.mul_le_mul_right n hm
  have h4 : (n + 1) * (((R / (n + 1)) ^ 2 + R ^ 2 / (n + 1)) * n) ≤ (n + 1) * R ^ 2 := by
    calc
      (n + 1) * (((R / (n + 1)) ^ 2 + R ^ 2 / (n + 1)) * n)
          = (R / (n + 1) * (n + 1)) * (R / (n + 1) * n) +
              (R ^ 2 / (n + 1) * (n + 1)) * n := by ring
      _ ≤ R * R + R ^ 2 * n := Nat.add_le_add h2 h3
      _ = (n + 1) * R ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

private lemma sum_div_sq_Icc3_le (R : ℕ) :
    ∀ n : ℕ, 2 ≤ n → (∑ d ∈ Icc 3 n, (R / d) ^ 2) + R ^ 2 / n ≤ R ^ 2 / 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      have h_empty : Icc (3 : ℕ) (1 + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h_empty, Finset.sum_empty, zero_add]
    · have hk2 : 2 ≤ k := by omega
      have hsplit : Icc 3 (k + 1) = insert (k + 1) (Icc 3 k) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnotmem : k + 1 ∉ Icc 3 k := by
        simp only [mem_Icc]
        omega
      rw [hsplit, sum_insert hnotmem]
      have hstep : (R / (k + 1)) ^ 2 + R ^ 2 / (k + 1) ≤ R ^ 2 / k :=
        div_sq_step R k (by omega)
      have hih := ih hk2
      omega

private lemma four_mul_sum_div_sq_le (R : ℕ) :
    4 * ∑ d ∈ Icc 2 R, (R / d) ^ 2 ≤ 3 * R ^ 2 := by
  by_cases hR : R < 2
  · have h_empty : Icc 2 R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    omega
  · have hR2 : 2 ≤ R := by omega
    have hsplit : Icc 2 R = insert 2 (Icc 3 R) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : 2 ∉ Icc 3 R := by
      simp only [mem_Icc]
      omega
    rw [hsplit, sum_insert hnotmem]
    have hsum3 : ∑ d ∈ Icc 3 R, (R / d) ^ 2 ≤ R ^ 2 / 2 := by
      exact (Nat.le_add_right _ _).trans (sum_div_sq_Icc3_le R R hR2)
    have h2 : 4 * (R / 2) ^ 2 ≤ R ^ 2 := by
      have hdiv : R / 2 * 2 ≤ R := Nat.div_mul_le_self R 2
      calc
        4 * (R / 2) ^ 2 = (R / 2 * 2) * (R / 2 * 2) := by ring
        _ ≤ R * R := Nat.mul_le_mul hdiv hdiv
        _ = R ^ 2 := by ring
    have h3 : 4 * (R ^ 2 / 2) ≤ 2 * R ^ 2 := by
      have hdiv : R ^ 2 / 2 * 2 ≤ R ^ 2 := Nat.div_mul_le_self (R ^ 2) 2
      omega
    omega

theorem primitive_count (R : ℕ) : R^2 ≤ 4 * (primitiveDirs R).card := by
  let S : Finset (ℕ × ℕ) := (Icc 1 R) ×ˢ (Icc 1 R)
  let nonPrim : Finset (ℕ × ℕ) := S.filter fun v => ¬ Nat.Coprime v.1 v.2
  have hS : S.card = R ^ 2 := by
    dsimp only [S]
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  have hpart : (primitiveDirs R).card + nonPrim.card = S.card := by
    exact card_filter_add_card_filter_not (fun v : ℕ × ℕ => Nat.Coprime v.1 v.2)
  let grid (d : ℕ) : Finset (ℕ × ℕ) :=
    ((Icc 1 (R / d)) ×ˢ (Icc 1 (R / d))).image fun p => (d * p.1, d * p.2)
  have hsub : nonPrim ⊆ (Icc 2 R).biUnion grid := by
    intro v hv
    simp only [nonPrim, S, mem_filter, mem_product, mem_Icc] at hv
    rcases hv with ⟨⟨⟨hv1_lo, hv1_hi⟩, ⟨hv2_lo, hv2_hi⟩⟩, hnc⟩
    rw [mem_biUnion]
    let d := Nat.gcd v.1 v.2
    have hd1 : d ∣ v.1 := Nat.gcd_dvd_left v.1 v.2
    have hd2 : d ∣ v.2 := Nat.gcd_dvd_right v.1 v.2
    have hd_pos : 0 < d := by
      rcases hd1 with ⟨k, hk⟩
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at hk
      omega
    have h1le : d ≤ v.1 := Nat.le_of_dvd (by omega) hd1
    have h2le : d ≤ v.2 := Nat.le_of_dvd (by omega) hd2
    have hne1 : d ≠ 1 := hnc
    refine ⟨d, ?_, ?_⟩
    · rw [mem_Icc]
      omega
    · simp only [grid, mem_image, mem_product, mem_Icc]
      refine ⟨(v.1 / d, v.2 / d), ?_, ?_⟩
      · exact ⟨⟨Nat.div_pos h1le hd_pos, Nat.div_le_div_right hv1_hi⟩,
          ⟨Nat.div_pos h2le hd_pos, Nat.div_le_div_right hv2_hi⟩⟩
      · exact Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)
  have hcard_nonPrim : nonPrim.card ≤ ∑ d ∈ Icc 2 R, (R / d) ^ 2 := by
    calc
      nonPrim.card ≤ ((Icc 2 R).biUnion grid).card := card_le_card hsub
      _ ≤ ∑ d ∈ Icc 2 R, (grid d).card := card_biUnion_le
      _ ≤ ∑ d ∈ Icc 2 R, (R / d) ^ 2 := by
        refine sum_le_sum fun d _ => ?_
        calc
          (grid d).card ≤ ((Icc 1 (R / d)) ×ˢ (Icc 1 (R / d))).card := card_image_le
          _ = (R / d) ^ 2 := by
            rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
            ring
  have hbound : 4 * ∑ d ∈ Icc 2 R, (R / d) ^ 2 ≤ 3 * R ^ 2 := four_mul_sum_div_sq_le R
  omega

theorem primitive_unique {R : ℕ} {v w : ℕ × ℕ} (hv : v ∈ primitiveDirs R)
    (hw : w ∈ primitiveDirs R) (h : v.1 * w.2 = w.1 * v.2) : v = w := by
  have hcop_v : Nat.Coprime v.1 v.2 := (mem_filter.mp hv).2
  have hcop_w : Nat.Coprime w.1 w.2 := (mem_filter.mp hw).2
  have hd1 : v.1 ∣ w.1 := hcop_v.dvd_of_dvd_mul_right ⟨w.2, h.symm⟩
  have hd2 : w.1 ∣ v.1 := hcop_w.dvd_of_dvd_mul_right ⟨v.2, h⟩
  have h1 : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have hdv2 : v.2 ∣ v.1 * w.2 := by
    rw [h]
    exact Nat.dvd_mul_left v.2 w.1
  have hdw2 : w.2 ∣ w.1 * v.2 := by
    rw [← h]
    exact Nat.dvd_mul_left w.2 v.1
  have hd3 : v.2 ∣ w.2 := hcop_v.symm.dvd_of_dvd_mul_left hdv2
  have hd4 : w.2 ∣ v.2 := hcop_w.symm.dvd_of_dvd_mul_left hdw2
  have h2 : v.2 = w.2 := Nat.dvd_antisymm hd3 hd4
  exact Prod.ext h1 h2

#print axioms primitive_count
#print axioms primitive_unique
end

end Orchard.Grid
