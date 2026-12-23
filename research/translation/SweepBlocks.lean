import research.translation.CIntervals

/-! Parameterized block cover and 1D interval schedule for the 9-DOF sweep.
Removes all hard-coded scale exponents from `CIncidence.Blocks` and
`CIntervals.Schedule`, taking free block length `g ≥ 1` and abstract local
block bound `hloc`. -/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- A parameterized cover of all incidences of `F` by at most `K` blocks of
size at most `g` with total visitor count at most `V_tot`. -/
structure ParamBlocks (F : Finset (Finset Point)) (K g V_tot : ℕ) where
  I : Finset ℕ
  B : ℕ → Finset Point
  V : ℕ → Finset (Finset Point)
  blocks_le : I.card ≤ K
  block_size : ∀ i ∈ I, (B i).card ≤ g
  valid : ∀ i ∈ I, V i ⊆ F
  visits_le : ∑ i ∈ I, (V i).card ≤ V_tot
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ i ∈ I, X ∈ V i ∧ p ∈ B i

namespace ParamBlocks

theorem incidence {F : Finset (Finset Point)} {K g V_tot C_loc : ℕ}
    (w : ParamBlocks F K g V_tot)
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    ∑ X ∈ F, X.card ≤ 9 * V_tot + K * C_loc * g ^ 9 := by
  have hle (X) (hx : X ∈ F) :
      X.card ≤ ∑ i ∈ w.I, if X ∈ w.V i then (X ∩ w.B i).card else 0 := by
    let U := fun i => if X ∈ w.V i then X ∩ w.B i else ∅
    have sub : X ⊆ w.I.biUnion U := by
      intro p hp
      obtain ⟨i, hi, hv, hp'⟩ := w.covers X hx p hp
      exact mem_biUnion.mpr ⟨i, hi, by
        simpa only [U, ite_eq_left hv] using mem_inter.mpr ⟨hp, hp'⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    refine sum_le_sum fun i _ => ?_
    unfold U
    split <;> simp
  apply (sum_le_sum hle).trans
  rw [sum_comm]
  have hi (i) (h : i ∈ w.I) :
      (∑ X ∈ F, if X ∈ w.V i then (X ∩ w.B i).card else 0) ≤
        9 * (w.V i).card + C_loc * g ^ 9 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (w.valid i h)]
    exact (hloc (w.V i) (w.valid i h) (w.B i)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left C_loc (Nat.pow_le_pow_left (w.block_size i h) 9)) _)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_left 9 w.visits_le) ?_
  calc
    w.I.card * (C_loc * g ^ 9) ≤ K * (C_loc * g ^ 9) :=
      Nat.mul_le_mul_right _ w.blocks_le
    _ = K * C_loc * g ^ 9 := by rw [Nat.mul_assoc]

end ParamBlocks

/-- A parameterized one-dimensional interval schedule on `T_ev` events with at
most `M_p` pieces and maximum pointwise active depth `D_p`. -/
structure ParamSchedule (F : Finset (Finset Point)) (T_ev M_p D_p : ℕ) where
  event : ℕ → Point
  pieces : Finset Piece
  label : Piece → Finset Point
  start : Piece → ℕ
  stop : Piece → ℕ
  valid : ∀ i ∈ pieces, label i ∈ F
  size : pieces.card ≤ M_p
  depth : ∀ t : ℕ, (pieces.filter fun i => start i ≤ t ∧ t ≤ stop i).card ≤ D_p
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ i ∈ pieces, label i = X ∧
    ∃ t < T_ev, event t = p ∧ start i ≤ t ∧ t ≤ stop i

namespace ParamSchedule

/-- Partition `range T_ev` into `T_ev / g + 1` contiguous blocks of length at
most `g` (filtering out-of-bounds tail indices `j * g + r ≥ T_ev`). -/
def blocks {F : Finset (Finset Point)} {T_ev M_p D_p : ℕ}
    (w : ParamSchedule F T_ev M_p D_p) {g : ℕ} (hg : 1 ≤ g) :
    ParamBlocks F (T_ev / g + 1) g ((T_ev / g + 1) * D_p + M_p) := by
  have hg_pos : 0 < g := by omega
  let K := T_ev / g + 1
  let I := range K
  let B := fun j =>
    ((range g).filter fun r => j * g + r < T_ev).image fun r => w.event (j * g + r)
  let live := fun t => w.pieces.filter fun i => w.start i ≤ t ∧ t ≤ w.stop i
  let first := fun j => w.pieces.filter fun i => w.start i / g = j
  let V := fun j => (live (j * g) ∪ first j).image w.label
  refine ⟨I, B, V, (card_range K).le, ?_, ?_, ?_, ?_⟩
  · intro j _
    exact card_image_le.trans ((card_filter_le _ _).trans (card_range g).le)
  · intro j _ X hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact w.valid i ((mem_union.mp hi).elim
      (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))
  · have cost (j) (_ : j ∈ I) : (V j).card ≤ D_p + (first j).card :=
      card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_right (w.depth _) _))
    have ht : ∑ j ∈ I, (first j).card ≤ M_p := by
      unfold first
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le _ _).trans w.size
    apply (sum_le_sum cost).trans
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_range]
    exact Nat.add_le_add_left ht _
  · intro X hx p hy
    obtain ⟨i, hi, rfl, t, ht, rfl, h1, h2⟩ := w.covers X hx p hy
    let j := t / g
    have hj : j ∈ I := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le))
    have h0 : j * g ≤ t := Nat.div_mul_le_self t g
    refine ⟨j, hj, mem_image.mpr ⟨i, mem_union.mpr ?_, rfl⟩, ?_⟩
    · by_cases ha : w.start i ≤ j * g
      · exact Or.inl (mem_filter.mpr ⟨hi, ha, h0.trans h2⟩)
      have hl : w.start i / g ≤ j := Nat.div_le_div_right h1
      have hb : j ≤ w.start i / g := (Nat.le_div_iff_mul_le hg_pos).mpr (le_of_not_ge ha)
      exact Or.inr (mem_filter.mpr ⟨hi, le_antisymm hl hb⟩)
    · have hEq : j * g + t % g = t := Nat.div_add_mod' t g
      exact mem_image.mpr ⟨t % g,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt t hg_pos), hEq.symm ▸ ht⟩,
        congrArg w.event hEq⟩

theorem blocks_incidence {F : Finset (Finset Point)} {T_ev M_p D_p g C_loc : ℕ}
    (w : ParamSchedule F T_ev M_p D_p) (hg : 1 ≤ g)
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    ∑ X ∈ F, X.card ≤
      9 * ((T_ev / g + 1) * D_p + M_p) + (T_ev / g + 1) * C_loc * g ^ 9 :=
  (w.blocks hg).incidence hloc

end ParamSchedule

#print axioms ParamBlocks.incidence
#print axioms ParamSchedule.blocks
#print axioms ParamSchedule.blocks_incidence

end Orchard.RealRows.TheoremC
