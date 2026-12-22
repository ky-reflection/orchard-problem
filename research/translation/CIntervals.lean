import research.translation.CIncidence

/-! A one-dimensional sufficient condition for the incidence step. Event
indices may repeat a point. Intervals may overcover the actual incidences. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

abbrev Piece := ℕ × ℕ × ℕ

structure Schedule (F : Finset (Finset Point)) (q : ℕ) where
  event : ℕ → Point
  pieces : Finset Piece
  label : Piece → Finset Point
  start : Piece → ℕ
  stop : Piece → ℕ
  valid : ∀ i ∈ pieces, label i ∈ F
  size : pieces.card ≤ q^1474
  depth : ∀ t : ℕ, (pieces.filter fun i => start i ≤ t ∧ t ≤ stop i).card ≤ q^511
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ i ∈ pieces, label i = X ∧
    ∃ t < q^1002, event t = p ∧ start i ≤ t ∧ t ≤ stop i

theorem Schedule.blocks {F : Finset (Finset Point)} {q : ℕ}
    (w : Schedule F q) (hq : 2 ≤ q) : Blocks F q := by
  have hp : 0 < q := by omega
  let L := q^30
  have hL : 0 < L := pow_pos hp _
  let I := range (q^972)
  let B := fun j => (range L).image (fun r => w.event (j*L+r))
  let live := fun t => w.pieces.filter fun i => w.start i ≤ t ∧ t ≤ w.stop i
  let first := fun j => w.pieces.filter fun i => w.start i / L = j
  let V := fun j => (live (j*L) ∪ first j).image w.label
  have hI : I.card = q^972 := card_range _
  refine ⟨I,B,V,hI.le.trans (Nat.pow_le_pow_right hp (by decide)),?_,?_,?_,?_⟩
  · intro j _
    exact card_image_le.trans (card_range L).le
  · intro j _ X hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact w.valid i ((mem_union.mp hi).elim
      (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))
  · have cost (j) (_ : j ∈ I) : (V j).card ≤ q^511 + (first j).card :=
      card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_right (w.depth _) _))
    have ht : ∑ j ∈ I, (first j).card ≤ q^1474 := by
      unfold first
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le _ _).trans w.size
    apply (sum_le_sum cost).trans
    rw [sum_add_distrib,sum_const,smul_eq_mul,hI,← pow_add]
    have he := Nat.pow_le_pow_right hp (show 1474 ≤ 972+511 by decide)
    have hf := Nat.mul_le_mul_right (q^(972+511)) hq
    rw [← pow_succ'] at hf
    have hg := Nat.pow_le_pow_right hp (show 972+511+1 ≤ 1485 by decide)
    omega
  · intro X hx p hy
    obtain ⟨i,hi,rfl,t,ht,rfl,h1,h2⟩ := w.covers X hx p hy
    let j := t/L
    have hj : j ∈ I := by
      rw [mem_range,Nat.div_lt_iff_lt_mul hL]
      unfold L
      rw [← pow_add]
      exact ht
    have h0 : j*L ≤ t := Nat.div_mul_le_self _ _
    refine ⟨j,hj,mem_image.mpr ⟨i,mem_union.mpr ?_,rfl⟩,?_⟩
    · by_cases ha : w.start i ≤ j*L
      · exact Or.inl (mem_filter.mpr ⟨hi,ha,h0.trans h2⟩)
      have hl : w.start i / L ≤ j := Nat.div_le_div_right h1
      have hb : j ≤ w.start i / L := (Nat.le_div_iff_mul_le hL).mpr (le_of_not_ge ha)
      exact Or.inr (mem_filter.mpr ⟨hi,le_antisymm hl hb⟩)
    · exact mem_image.mpr ⟨t%L,mem_range.mpr (Nat.mod_lt _ hL),
        congrArg w.event (Nat.div_add_mod' t L)⟩

def ScheduleGoal : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (S : Finset Point) (F : Finset (Finset Point)),
    S.card ≤ q^1001 → F.card = q^990 →
    (∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503) → Nonempty (Schedule F q)

theorem incidence_of_schedule (h : ScheduleGoal) : IncidenceGoal := by
  apply incidence_of_blocks
  obtain ⟨q₀,hg⟩ := h
  refine ⟨max 2 q₀,?_⟩
  intro q hq S F hs hf hw
  obtain ⟨w⟩ := hg q (by omega) S F hs hf hw
  exact w.blocks (by omega)

theorem conditional_via_schedule (conics : ConicGoal) (sweep : ScheduleGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_C conics (incidence_of_schedule sweep) pencils grids

#print axioms Schedule.blocks
#print axioms conditional_via_schedule
end Orchard.RealRows.TheoremC
