import Orchard.WiringOffset

/-!
# The staircase forced by two empty sectors

The two orders by the diagonal coordinate disagree only in their
tie breaking. Every internal tie reverses its two entries. The
horizontal and vertical pairs then give the same increasing sequence
of coordinates, up to translation.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {X Y Z : α → ℝ} {v w : ℕ → α} {i j m : ℕ}

theorem Indexed.primary_le (hv : Indexed T (Before Z X) v)
    (hw : Indexed T (Before Z Y) w)
    (hi : i < T.card) (hj : j < T.card) (hij : i ≤ j) : Z (v i) ≤ Z (w j) := by
  by_contra! h
  have h₁ : range (j+1) ⊆ (range T.card).filter fun k => Z (w k) < Z (v i) := by
    intro k hk
    have := mem_range.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rcases lt_or_eq_of_le (by omega : k ≤ j) with hkj|rfl
    · rcases (hw.order _ (by omega) _ hj).mpr hkj with h'|h'
      · exact h'.trans h
      exact h'.1.trans_lt h
    exact h
  have h₂ : ((range T.card).filter fun k => Z (v k) < Z (v i)) ⊆ range i := by
    intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    exact mem_range.mpr ((hv.order _ (mem_range.mp hk) _ hi).mp (.inl he))
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  rw [card_range,hw.relabel.filter_card (Q:=fun b => Z b < Z (v i)) (fun _ _ => Iff.rfl)] at h₃
  rw [card_range,hv.relabel.filter_card (Q:=fun b => Z b < Z (v i)) (fun _ _ => Iff.rfl)] at h₄
  omega

theorem ParallelOrder.strict (hv : ParallelOrder T X Z v) (ht : T.card = 2*m)
    (hx : Twice T X) (hi : i < m) : Z (v (2*i)) < Z (v (2*i+1)) := by
  have he := hv.1.paired hx ht hi
  have h := (hv.1.order (2*i) (by omega) (2*i+1) (by omega)).mpr (by omega)
  exact (h.resolve_left he.not_lt).2

theorem ParallelOrder.position (hv : ParallelOrder T X Z v) (hw : Indexed T (Before Z Y) w)
    (ht : T.card = 2*m) (hx : Twice T X) (hi : i < T.card) (hj : j < T.card)
    (he : v i = w j) :
    i = j ∨ i%2 = 1 ∧ j = i+1 ∨ j%2 = 1 ∧ i = j+1 := by
  have h (k : ℕ) (hk : k < m) :
      ¬ (i ≤ 2*k ∧ 2*k+1 ≤ j) ∧ ¬ (j ≤ 2*k ∧ 2*k+1 ≤ i) := by
    have hs := hv.strict ht hx hk
    constructor
    · rintro ⟨h₁,h₂⟩
      have hu := hv.2.primary_le hv.2 hi (by omega) h₁
      have hw := hv.2.primary_le hw (by omega) hj h₂
      rw [he] at hu
      exact (hu.trans_lt hs).not_ge hw
    rintro ⟨h₁,h₂⟩
    have hu := hw.primary_le hv.2 hj (by omega) h₁
    have hw := hv.2.primary_le hv.2 (by omega) hi h₂
    rw [he] at hw
    exact (hu.trans_lt hs).not_ge hw
  have := h (i/2) (by omega)
  have := h (j/2) (by omega)
  by_cases h₁ : i/2+1 < m
  · have := h (i/2+1) h₁
    by_cases h₂ : j/2+1 < m
    · have := h (j/2+1) h₂
      omega
    omega
  by_cases h₂ : j/2+1 < m
  · have := h (j/2+1) h₂
    omega
  omega

theorem parallel_match (hv : ParallelOrder T X (X+Y) v) (hw : ParallelOrder T Y (X+Y) w)
    (ht : T.card = 2*m) (hm : 0 < m) (hx : Twice T X) (hz : Offset T (X+Y)) :
    v 0 = w 0 ∧ v (2*m-1) = w (2*m-1) ∧
      ∀ i, i+1 < m → v (2*i+1) = w (2*i+2) ∧ v (2*i+2) = w (2*i+1) := by
  have hs (i : ℕ) (hi : i < T.card) :
      ∃ j < T.card, v i = w j ∧
        (i = j ∨ i%2 = 1 ∧ j = i+1 ∨ j%2 = 1 ∧ i = j+1) := by
    obtain ⟨j,hj,he⟩ := hw.2.onto _ (hv.2.inside _ hi)
    exact ⟨j,hj,he.symm,hv.position hw.2 ht hx hi hj he.symm⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,hj,he,h⟩ := hs 0 (by omega)
    exact he.trans (congrArg w (by omega))
  · obtain ⟨j,hj,he,h⟩ := hs (2*m-1) (by omega)
    exact he.trans (congrArg w (by omega))
  intro i hi
  obtain ⟨j,hj,he,hj'⟩ := hs (2*i+1) (by omega)
  obtain ⟨k,hk,hf,hk'⟩ := hs (2*i+2) (by omega)
  have h₁ := hz (2*i+1) (by omega) (by omega) _ _ hv.2
  have h₂ := (hv.2.order (2*i+1) (by omega) (2*i+2) (by omega)).mpr (by omega)
  have h₃ : k < j := by
    rw [← hw.2.order _ hk _ hj,← he,← hf]
    refine Or.inr ⟨h₁.symm,?_⟩
    have hx := (h₂.resolve_left h₁.not_lt).2
    simp only [Pi.add_apply] at h₁
    linarith only [hx,h₁]
  exact ⟨he.trans (congrArg w (by omega)),hf.trans (congrArg w (by omega))⟩

/-- At the two corners the same level occurs on both coordinates.
Between them, consecutive levels occur in both possible orders. -/
structure Staircase (T : Finset α) (X Y : α → ℝ) (m : ℕ) (v : ℕ → α)
    (t : ℕ → ℝ) (d : ℝ) : Prop where
  size : T.card = 2*m
  order : Indexed T (Before (X+Y) X) v
  strict : ∀ i j, i < j → j < m → t i < t j
  first : X (v 0) = t 0 ∧ Y (v 0) = t 0 + d
  last : X (v (2*m-1)) = t (m-1) ∧ Y (v (2*m-1)) = t (m-1) + d
  sides : ∀ i, i+1 < m →
    X (v (2*i+1)) = t i ∧ Y (v (2*i+1)) = t (i+1) + d ∧
    X (v (2*i+2)) = t (i+1) ∧ Y (v (2*i+2)) = t i + d

theorem parallel_staircase (hv : ParallelOrder T X (X+Y) v) (hw : ParallelOrder T Y (X+Y) w)
    (ht : T.card = 2*m) (hm : 0 < m) (hx : Twice T X) (hy : Twice T Y)
    (hz : Offset T (X+Y)) : ∃ t d, Staircase T X Y m v t d := by
  obtain ⟨h₀,h₁,h₂⟩ := parallel_match hv hw ht hm hx hz
  let t (i : ℕ) := X (v (2*i))
  let d := Y (v 0) - X (v 0)
  have hY (i : ℕ) (hi : i < m) : Y (w (2*i)) = t i + d := by
    induction i with
    | zero => simp only [t,d,Nat.mul_zero,h₀]; ring
    | succ i ih =>
      obtain ⟨ha,hb⟩ := h₂ i hi
      have he := hz (2*i+1) (by omega) (by omega) _ _ hv.2
      have h₃ := hv.1.paired hx ht (i:=i) (by omega)
      have h₄ := hw.1.paired hy ht (i:=i) (by omega)
      simp only [t,Nat.mul_succ,← ha]
      simp only [Pi.add_apply] at he
      rw [← hb] at h₄
      have h₅ := ih (by omega)
      unfold t at h₅
      linarith only [he,h₃,h₄,h₅]
  refine ⟨t,d,ht,hv.2,?_,⟨rfl,by unfold t d; simp⟩,?_,?_⟩
  · intro i j hij hj
    have h₁ := hz (2*i+1) (by omega) (by omega) _ _ hv.2
    have h₂ := (hv.2.order (2*i+1) (by omega) (2*i+2) (by omega)).mpr (by omega)
    have h₃ := (h₂.resolve_left h₁.not_lt).2
    have h₄ := hv.1.primary_le hv.1 (i:=2*i+2) (j:=2*j) (by omega) (by omega) (by omega)
    unfold t
    rw [hv.1.paired hx ht (i:=i) (by omega)]
    exact h₃.trans_le h₄
  · rw [show 2*m-1 = 2*(m-1)+1 by omega]
    refine ⟨(hv.1.paired hx ht (by omega)).symm,?_⟩
    rw [show 2*(m-1)+1 = 2*m-1 by omega,h₁,show 2*m-1 = 2*(m-1)+1 by omega,
      ← hw.1.paired hy ht (by omega),hY _ (by omega)]
  intro i hi
  obtain ⟨ha,hb⟩ := h₂ i hi
  refine ⟨(hv.1.paired hx ht (by omega)).symm,?_,by simp only [t,Nat.mul_succ],?_⟩
  · rw [ha,← hY _ hi,Nat.mul_succ]
  rw [hb,← hw.1.paired hy ht (by omega),hY _ (by omega)]

end Orchard.Wiring

#print axioms Orchard.Wiring.parallel_staircase
