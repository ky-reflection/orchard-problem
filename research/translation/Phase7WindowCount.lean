import research.translation.SparseGrid
import research.translation.VectorGap

/-!
# Finite Window & Block Double-Counting (Phase 7.1B)

Pure finite combinatorics decoupled from geometry:
1. Contiguous block cover of `Ico 1 (m - 1)` by blocks of length `t` with multiplicity `≤ 2`.
2. Bad-window counting on an interval (`t` cancels cleanly).
3. General bounded-multiplicity family aggregation and window double-counting.
4. Symmetric triple-predicate pruning loss.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Grid

/-- Starting indices of contiguous length-`t` blocks covering `Ico 1 (m - 1)`
with pointwise multiplicity at most `2`. -/
def blockStarts (m t : ℕ) : Finset ℕ :=
  ((range ((m - 2) / t)).image fun k => 1 + k * t) ∪ {m - 1 - t}

theorem blockStarts_bounds {m t a : ℕ} (ht : 0 < t) (hm : t + 2 ≤ m)
    (ha : a ∈ blockStarts m t) : 0 < a ∧ a + t < m := by
  simp only [blockStarts, mem_union, mem_image, mem_range, mem_singleton] at ha
  rcases ha with ⟨k, hk, rfl⟩ | rfl
  · refine ⟨by omega, ?_⟩
    have h1 : (k + 1) * t ≤ ((m - 2) / t) * t := Nat.mul_le_mul_right t hk
    have h2 : ((m - 2) / t) * t ≤ m - 2 := Nat.div_mul_le_self (m - 2) t
    have h3 : k * t + t = (k + 1) * t := by ring
    omega
  · omega

theorem blockStarts_cover {m t i : ℕ} (ht : 0 < t) (hm : t + 2 ≤ m)
    (hi : i ∈ Ico 1 (m - 1)) :
    ∃ a ∈ blockStarts m t, a ≤ i ∧ i < a + t := by
  rw [mem_Ico] at hi
  let q := (m - 2) / t
  let k := (i - 1) / t
  by_cases hk : k < q
  · refine ⟨1 + k * t, ?_, ?_, ?_⟩
    · simp only [blockStarts, mem_union, mem_image, mem_range]
      exact Or.inl ⟨k, hk, rfl⟩
    · have hle : k * t ≤ i - 1 := Nat.div_mul_le_self (i - 1) t
      omega
    · have hmod : k * t + (i - 1) % t = i - 1 := by
        dsimp only [k]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (i - 1) t
      have hrem := Nat.mod_lt (i - 1) ht
      omega
  · refine ⟨m - 1 - t, ?_, ?_, ?_⟩
    · simp only [blockStarts, mem_union, mem_singleton]
      exact Or.inr trivial
    · have hqle : q * t ≤ k * t := Nat.mul_le_mul_right t (Nat.le_of_not_lt hk)
      have hkle : k * t ≤ i - 1 := Nat.div_mul_le_self (i - 1) t
      have hmod : q * t + (m - 2) % t = m - 2 := by
        dsimp only [q]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (m - 2) t
      have hrem := Nat.mod_lt (m - 2) ht
      omega
    · omega

theorem blockStarts_mult_le (m t j : ℕ) :
    ((blockStarts m t).filter fun a => a ≤ j ∧ j < a + t).card ≤ 2 := by
  let S1 := (range ((m - 2) / t)).image fun k => 1 + k * t
  have hsub :
      ((blockStarts m t).filter fun a => a ≤ j ∧ j < a + t) ⊆
        (S1.filter fun a => a ≤ j ∧ j < a + t) ∪ {m - 1 - t} := by
    intro a ha
    obtain ⟨haB, hrange⟩ := mem_filter.mp ha
    simp only [blockStarts, mem_union, mem_singleton] at haB
    rcases haB with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, hrange⟩)
    · exact mem_union_right _ (mem_singleton.mpr h2)
  have hcard1 : (S1.filter fun a => a ≤ j ∧ j < a + t).card ≤ 1 := by
    rw [card_le_one]
    intro a₁ ha₁ a₂ ha₂
    obtain ⟨h1S, h1l, h1u⟩ := mem_filter.mp ha₁
    obtain ⟨h2S, h2l, h2u⟩ := mem_filter.mp ha₂
    obtain ⟨k₁, _, rfl⟩ := mem_image.mp h1S
    obtain ⟨k₂, _, rfl⟩ := mem_image.mp h2S
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · have hle : (k₁ + 1) * t ≤ k₂ * t := Nat.mul_le_mul_right t hlt
        have hmul : k₁ * t + t = (k₁ + 1) * t := by ring
        omega
      · exact heq
      · have hle : (k₂ + 1) * t ≤ k₁ * t := Nat.mul_le_mul_right t hgt
        have hmul : k₂ * t + t = (k₂ + 1) * t := by ring
        omega
    rw [hk]
  calc
    ((blockStarts m t).filter fun a => a ≤ j ∧ j < a + t).card
        ≤ ((S1.filter fun a => a ≤ j ∧ j < a + t) ∪ {m - 1 - t}).card := card_le_card hsub
    _ ≤ (S1.filter fun a => a ≤ j ∧ j < a + t).card + ({m - 1 - t} : Finset ℕ).card :=
          card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hcard1 (by simp)
    _ = 2 := rfl

/-- A block of length `t` starting at `a` is good if at least half of its
elements avoid `bad`. -/
def goodBlock (bad : ℕ → Prop) (t a : ℕ) : Prop :=
  t ≤ 2 * ((range t).filter fun k => ¬ bad (a + k)).card

theorem not_goodBlock_le (bad : ℕ → Prop) (t a : ℕ) (h : ¬ goodBlock bad t a) :
    t ≤ 2 * ((range t).filter fun k => bad (a + k)).card := by
  have hsplit := card_filter_add_card_filter_not (s := range t) (fun k => bad (a + k))
  rw [card_range] at hsplit
  unfold goodBlock at h
  omega

/-- Indices in `Ico 1 (m - 1)` not covered by any good length-`t` block. -/
def badIndices (m t : ℕ) (bad : ℕ → Prop) : Finset ℕ :=
  (Ico 1 (m - 1)).filter fun i =>
    ¬ ∃ a ∈ blockStarts m t, a ≤ i ∧ i < a + t ∧ goodBlock bad t a

theorem badIndices_card_le (m t : ℕ) (bad : ℕ → Prop) (ht : 0 < t) (hm : t + 2 ≤ m) :
    (badIndices m t bad).card ≤ 4 * ((Ico 1 (m - 1)).filter bad).card := by
  let B := (blockStarts m t).filter fun a => ¬ goodBlock bad t a
  let badPts := (Ico 1 (m - 1)).filter bad
  have hcov : badIndices m t bad ⊆ B.biUnion fun a => Ico a (a + t) := by
    intro i hi
    obtain ⟨hiIco, hno⟩ := mem_filter.mp hi
    obtain ⟨a, ha, hal, hau⟩ := blockStarts_cover ht hm hiIco
    refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, ?_⟩, mem_Ico.mpr ⟨hal, hau⟩⟩
    intro hgood
    exact hno ⟨a, ha, hal, hau, hgood⟩
  have hstep1 : (badIndices m t bad).card ≤ B.card * t := by
    calc
      (badIndices m t bad).card
          ≤ (B.biUnion fun a => Ico a (a + t)).card := card_le_card hcov
      _ ≤ ∑ a ∈ B, (Ico a (a + t)).card := card_biUnion_le
      _ = ∑ _a ∈ B, t := by
            refine sum_congr rfl fun a _ => ?_
            rw [Nat.card_Ico]
            omega
      _ = B.card * t := by rw [sum_const, smul_eq_mul]
  have hbij : ∀ a ∈ B,
      ((range t).filter fun k => bad (a + k)).card =
        (badPts.filter fun j => a ≤ j ∧ j < a + t).card := by
    intro a ha
    have hbounds := blockStarts_bounds ht hm (mem_filter.mp ha).1
    refine card_bij (fun k _ => a + k) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkr, hbad⟩ := mem_filter.mp hk
      rw [mem_range] at hkr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hbad⟩,
        by omega, by omega⟩
    · intro k₁ _ k₂ _ heq
      omega
    · intro j hj
      obtain ⟨hjB, hjl, hju⟩ := mem_filter.mp hj
      have hbad := (mem_filter.mp hjB).2
      refine ⟨j - a, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [Nat.add_sub_of_le hjl]
  have hstep2 : B.card * t ≤ 2 * ∑ a ∈ B, (badPts.filter fun j => a ≤ j ∧ j < a + t).card := by
    calc
      B.card * t = ∑ _a ∈ B, t := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ B, 2 * ((range t).filter fun k => bad (a + k)).card :=
            sum_le_sum fun a ha => not_goodBlock_le bad t a (mem_filter.mp ha).2
      _ = ∑ a ∈ B, 2 * (badPts.filter fun j => a ≤ j ∧ j < a + t).card :=
            sum_congr rfl fun a ha => by rw [hbij a ha]
      _ = 2 * ∑ a ∈ B, (badPts.filter fun j => a ≤ j ∧ j < a + t).card := by rw [mul_sum]
  have hswap :
      ∑ a ∈ B, (badPts.filter fun j => a ≤ j ∧ j < a + t).card =
        ∑ j ∈ badPts, (B.filter fun a => a ≤ j ∧ j < a + t).card := by
    simp_rw [card_filter]
    exact sum_comm
  have hmult :
      ∑ j ∈ badPts, (B.filter fun a => a ≤ j ∧ j < a + t).card ≤ 2 * badPts.card := by
    calc
      ∑ j ∈ badPts, (B.filter fun a => a ≤ j ∧ j < a + t).card
          ≤ ∑ j ∈ badPts, ((blockStarts m t).filter fun a => a ≤ j ∧ j < a + t).card := by
            refine sum_le_sum fun j _ => card_le_card ?_
            exact filter_subset_filter _ (filter_subset _ _)
      _ ≤ ∑ _j ∈ badPts, 2 := sum_le_sum fun j _ => blockStarts_mult_le m t j
      _ = 2 * badPts.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  calc
    (badIndices m t bad).card
        ≤ B.card * t := hstep1
    _ ≤ 2 * ∑ a ∈ B, (badPts.filter fun j => a ≤ j ∧ j < a + t).card := hstep2
    _ = 2 * ∑ j ∈ badPts, (B.filter fun a => a ≤ j ∧ j < a + t).card := by rw [hswap]
    _ ≤ 2 * (2 * badPts.card) := Nat.mul_le_mul_left 2 hmult
    _ = 4 * badPts.card := by ring

/-- Bounded-multiplicity family aggregation: if every element of `B` lies in at
most `μ` members of the family `(F k)_{k ∈ W}`, then the sum of intersection
sizes is at most `μ * B.card`. -/
theorem family_inter_sum_le {ι α : Type*} (W : Finset ι) (F : ι → Finset α)
    (B : Finset α) (μ : ℕ)
    (hmult : ∀ x ∈ B, (W.filter fun k => x ∈ F k).card ≤ μ) :
    ∑ k ∈ W, (F k ∩ B).card ≤ μ * B.card := by
  have hrew : ∀ k ∈ W, (F k ∩ B).card = ∑ x ∈ B, if x ∈ F k then 1 else 0 := by
    intro k _
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_inter, mem_filter, and_comm]
  calc
    ∑ k ∈ W, (F k ∩ B).card
        = ∑ k ∈ W, ∑ x ∈ B, if x ∈ F k then 1 else 0 := sum_congr rfl hrew
    _ = ∑ x ∈ B, ∑ k ∈ W, if x ∈ F k then 1 else 0 := sum_comm
    _ = ∑ x ∈ B, (W.filter fun k => x ∈ F k).card := by
          refine sum_congr rfl fun x _ => ?_
          rw [card_filter]
    _ ≤ ∑ _x ∈ B, μ := sum_le_sum hmult
    _ = μ * B.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

theorem family_inter_sum_le_of_subset {ι α : Type*} (W : Finset ι) (F : ι → Finset α)
    (S B : Finset α) (μ : ℕ) (hBS : B ⊆ S)
    (hmult : ∀ x ∈ S, (W.filter fun k => x ∈ F k).card ≤ μ) :
    ∑ k ∈ W, (F k ∩ B).card ≤ μ * B.card :=
  family_inter_sum_le W F B μ fun x hx => hmult x (hBS hx)

/-- General bounded-multiplicity window double-counting (arbitrary multiplicity `μ`). -/
theorem bad_window_count_general {ι α : Type*} (W W_bad : Finset ι) (U B : Finset α)
    (memW : ι → α → Prop) (t μ : ℕ)
    (hsub : W_bad ⊆ W)
    (hmult : ∀ x ∈ B, (W.filter fun w => memW w x).card ≤ μ)
    (hbad : ∀ w ∈ W_bad, t ≤ 2 * ((U.filter (memW w)) ∩ B).card) :
    t * W_bad.card ≤ 2 * μ * B.card := by
  have hagg : ∑ w ∈ W, ((U.filter (memW w)) ∩ B).card ≤ μ * B.card := by
    refine family_inter_sum_le W (fun w => U.filter (memW w)) B μ fun x hx => ?_
    refine (card_le_card ?_).trans (hmult x hx)
    intro w hw
    obtain ⟨hwW, hxw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwW, (mem_filter.mp hxw).2⟩
  calc
    t * W_bad.card = ∑ _w ∈ W_bad, t := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ w ∈ W_bad, 2 * ((U.filter (memW w)) ∩ B).card := sum_le_sum hbad
    _ = 2 * ∑ w ∈ W_bad, ((U.filter (memW w)) ∩ B).card := by rw [mul_sum]
    _ ≤ 2 * ∑ w ∈ W, ((U.filter (memW w)) ∩ B).card :=
          Nat.mul_le_mul_left 2 (sum_le_sum_of_subset hsub)
    _ ≤ 2 * (μ * B.card) := Nat.mul_le_mul_left 2 hagg
    _ = 2 * μ * B.card := by ring

/-- Scaled window double-counting where each point of `B` belongs to at most
`C * t` windows. -/
theorem bad_window_count_mul {ι α : Type*} (W W_bad : Finset ι) (U B : Finset α)
    (memW : ι → α → Prop) (t C : ℕ)
    (hsub : W_bad ⊆ W)
    (hmult : ∀ x ∈ B, (W.filter fun w => memW w x).card ≤ C * t)
    (hbad : ∀ w ∈ W_bad, t ≤ 2 * ((U.filter (memW w)) ∩ B).card) :
    t * W_bad.card ≤ 2 * C * t * B.card := by
  simpa only [mul_assoc] using bad_window_count_general W W_bad U B memW t (C * t) hsub hmult hbad

/-- Cancellation of `t > 0` in scaled window double-counting. -/
theorem bad_window_count {ι α : Type*} (W W_bad : Finset ι) (U B : Finset α)
    (memW : ι → α → Prop) (t C : ℕ)
    (ht : 0 < t)
    (hsub : W_bad ⊆ W)
    (hmult : ∀ x ∈ B, (W.filter fun w => memW w x).card ≤ C * t)
    (hbad : ∀ w ∈ W_bad, t ≤ 2 * ((U.filter (memW w)) ∩ B).card) :
    W_bad.card ≤ 2 * C * B.card := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * W_bad.card ≤ 2 * C * t * B.card :=
      bad_window_count_mul W W_bad U B memW t C hsub hmult hbad
    _ = t * (2 * C * B.card) := by ring

#print axioms blockStarts_bounds
#print axioms blockStarts_cover
#print axioms blockStarts_mult_le
#print axioms not_goodBlock_le
#print axioms badIndices_card_le
#print axioms family_inter_sum_le
#print axioms family_inter_sum_le_of_subset
#print axioms bad_window_count_general
#print axioms bad_window_count_mul
#print axioms bad_window_count

end Orchard.Grid

namespace Orchard.RealRows.TheoremC

/-- Restrict a triple system by a predicate on triples. -/
def pruneTriple (T : Triples) (P : Point → Point → Point → Prop) (x y z : Point) : Prop :=
  T x y z ∧ P x y z

theorem pruneTriple_linear {S : Finset Point} {T : Triples}
    {P : Point → Point → Point → Prop}
    (hT : linearTriple S T)
    (hP : ∀ x y z, P x y z → P y x z ∧ P x z y) :
    linearTriple S (pruneTriple T P) := by
  rintro x y z ⟨ht, hp⟩
  obtain ⟨hr, h1, h2⟩ := hT ht
  obtain ⟨hp1, hp2⟩ := hP x y z hp
  exact ⟨hr, ⟨h1, hp1⟩, ⟨h2, hp2⟩⟩

theorem pruneTriple_uncovered (S : Finset Point) (T : Triples)
    (P : Point → Point → Point → Prop) :
    uncovered S (pruneTriple T P) ≤
      uncovered S T + Grid.mass S S (fun x y => ∃ z ∈ S, T x y z ∧ ¬ P x y z) := by
  rw [uncovered, uncovered, Grid.mass, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h1 : x ≠ y ∧ ¬ ∃ z ∈ S, pruneTriple T P x y z
  · by_cases h2 : x ≠ y ∧ ¬ ∃ z ∈ S, T x y z
    · rw [ite_eq_left h1, ite_eq_left h2]
      omega
    · have h3 : ∃ z ∈ S, T x y z ∧ ¬ P x y z := by
        have hex : ∃ z ∈ S, T x y z := by
          by_contra hno
          exact h2 ⟨h1.1, hno⟩
        obtain ⟨z, hzS, htz⟩ := hex
        exact ⟨z, hzS, htz, fun hp => h1.2 ⟨z, hzS, htz, hp⟩⟩
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]
  · rw [ite_eq_right h1]
    exact Nat.zero_le _

#print axioms pruneTriple_linear
#print axioms pruneTriple_uncovered

end Orchard.RealRows.TheoremC
