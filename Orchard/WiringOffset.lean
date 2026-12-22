import Orchard.FibreSlot

/-!
# An offset sequence of double fibres

A schedule starting at a doubled projection cannot start with a
triple. If the target ties all adjacent pairs beginning at odd
indices, a nonempty schedule cannot end with a triple either.
A single pair move cannot be both the first and last move.

If exactly two wires have singleton values at the target, an empty
sector forces precisely this offset pattern of double fibres.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {α : Type} {T : Finset α} {X Z : α → ℝ} {v : ℕ → α}
  {k i j m n q : ℕ}

def Offset (T : Finset α) (Z : α → ℝ) : Prop :=
  ∀ k : ℕ, k+1 < T.card → k%2 = 1 → ∀ X v, Indexed T (Before Z X) v →
    Z (v k) = Z (v (k+1))

def ParallelOrder (T : Finset α) (X Z : α → ℝ) (v : ℕ → α) : Prop :=
  Indexed T (Before X Z) v ∧ Indexed T (Before Z X) v

theorem Indexed.no_even (hv : Indexed T (Before X Z) v) (ht : T.card = 2*m)
    (hx : Twice T X) (hk : k+1 < T.card) (he : k%2 = 0) :
    X (v k) = X (v (k+1)) := by
  have := hv.paired hx ht (i:=k/2) (by omega)
  rwa [show 2*(k/2) = k by omega] at this

theorem Indexed.no_first_triple (hv : Indexed T (Before X Z) v) (ht : T.card = 2*m)
    (hx : Twice T X) (h : Move T.card X Z v k 3) : False := by
  have := h.bound
  let a := k + k%2
  have he : k ≤ a ∧ a+1 < k+3 ∧ a%2 = 0 := by unfold a; omega
  exact (h.reversed _ _ he.1 (by omega : a < a+1) he.2.1).1.ne
    (hv.no_even ht hx (by omega) he.2.2)

theorem Move.no_last (h : Move T.card X Z v k n) (hz : Offset T Z)
    (hv : Indexed T (Before Z X) (fun a => v (mirror k n a)))
    (ha : k ≤ i) (hb : i+1 < k+n) (hc : i%2 = 1) : False := by
  have he : k ≤ mirror k n (i+1) ∧ mirror k n (i+1) < mirror k n i ∧
      mirror k n i < k+n := by
    unfold mirror
    split_ifs <;> omega
  exact (h.reversed _ _ he.1 he.2.1 he.2.2).2.ne
    (hz _ (hb.trans_le h.bound) hc _ _ hv)

theorem Schedule.offset_end (hs : Schedule T X Z v i j q) (hi : i = 0)
    (hz : Offset T Z) : Indexed T (Before Z X) v := by
  induction hs with
  | done hv => exact hv
  | pair => omega
  | @triple v k i j q hm _ ih =>
    let a := k + 1 - k%2
    have he : k ≤ a ∧ a+1 < k+3 ∧ a%2 = 1 := by unfold a; omega
    exact False.elim (hm.no_last hz (ih hi) he.1 he.2.1 he.2.2)

theorem Schedule.offset_start (hs : Schedule T X Z v i j q) (hi : i ≤ 1)
    (hv : Indexed T (Before X Z) v) (ht : T.card = 2*m)
    (hx : Twice T X) (hz : i = 0 ∨ Offset T Z) : Indexed T (Before Z X) v := by
  cases hs with
  | done hw => exact hw
  | triple hm _ => exact False.elim (hv.no_first_triple ht hx hm)
  | @pair _ k i j q hm hs =>
    have := hm.bound
    have hz := hz.resolve_left (by omega)
    have hh := hs.offset_end (by omega) hz
    by_cases h : k%2 = 1
    · exact False.elim (hm.no_last hz hh le_rfl (by omega) h)
    exact False.elim ((hm.reversed k (k+1) le_rfl (by omega) (by omega)).1.ne
      (hv.no_even ht hx (by omega) (by omega)))

theorem Sortable.parallel [DecidableEq α]
    (hs : Sortable T (Before Z X) (Before X Z) i j) (hi : i ≤ 1)
    (ht : T.card = 2*m) (hm : 0 < m) (hd : Separates T X Z)
    (hx : Twice T X) (hz : i = 0 ∨ Offset T Z) :
    ∃ v, ParallelOrder T X Z v := by
  obtain ⟨v,hv⟩ := hd.indexed (card_pos.mp (by omega))
  obtain ⟨q,hq⟩ := hs.schedule (active_start _ _ _) hv
  exact ⟨v,hv,hq.offset_start hi hv ht hx hz⟩

section Plane
variable {T : Finset Point} {X Y Z : Point → ℝ} {v : ℕ → Point}

theorem ParallelOrder.offset (h : ParallelOrder T X Z v) (ht : T.card = 2*m)
    (hx : Twice T X) (hz : (pairs T Z).card = m-1) : Offset T Z := by
  let f (z : ℝ) := (T.filter fun b => Z b < z).card / 2
  have hp (a : Point) (hf : (T.filter fun b => Z b = Z a).card = 2) :
      below T Z a % 2 = 1 ∧ below T Z a + 1 < T.card := by
    have := (below_boundary hf).trans_le (card_filter_le _ _)
    refine ⟨?_,by omega⟩
    by_contra he
    have hi := h.1.no_even (k:=below T Z a) ht hx (by omega) (by omega)
    have hj := (h.2.order (below T Z a) (by omega) (below T Z a+1) (by omega)).mpr (by omega)
    have h₁ := h.2.in_fibre hf le_rfl (by omega)
    have h₂ := h.2.in_fibre hf (i:=below T Z a+1) (by omega) (by omega)
    unfold Before at hj
    grind
  have he : (pairs T Z).image f = range (m-1) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      obtain ⟨hz,hf⟩ := mem_filter.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have := hp _ hf
      change f (Z a) ∈ range (m-1)
      rw [mem_range]
      change below T Z a / 2 < m-1
      omega
    rw [card_range,card_image_iff.mpr,hz]
    intro z hz w hw he
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    have := hp _ hz'
    have := hp _ hw'
    change below T Z a / 2 = below T Z b / 2 at he
    exact below_injective ha hb (by omega)
  intro k hk hk' Y w hw
  have hu : k/2 ∈ (pairs T Z).image f := by rw [he,mem_range]; omega
  obtain ⟨z,hz,he⟩ := mem_image.mp hu
  obtain ⟨hz,hf⟩ := mem_filter.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have := hp _ hf
  change below T Z a / 2 = k / 2 at he
  exact (hw.in_fibre hf (by omega) (by omega)).trans (hw.in_fibre hf (by omega) (by omega)).symm

theorem parallel_sectors (h : ExactChart T T X Y) (ht : T.card = 2*m) (hm : 0 < m)
    (hx : Twice T X) (hy : Twice T Y) (hz : (pairs T (X+Y)).card = m-1)
    (hi : innerCount T X Y ≤ 1) :
    Offset T (X+Y) ∧ ∃ v w, ParallelOrder T X (X+Y) v ∧ ParallelOrder T Y (X+Y) w := by
  have hb := h.add_right.sortable
  have hc := h.add_left.transpose.sortable
  rw [crossings_transpose T T (X+Y) Y 2] at hc
  unfold innerCount toDiagonal fromDiagonal at hi
  have ho : Offset T (X+Y) := by
    by_cases he : (crossings T T X (X+Y) 2).card = 0
    · obtain ⟨v,hv⟩ := hb.parallel (by omega) ht hm h.add_right.distinct hx (Or.inl he)
      exact ParallelOrder.offset hv ht hx hz
    obtain ⟨w,hw⟩ := hc.parallel (by omega) ht hm h.add_left.transpose.distinct hy (Or.inl (by omega))
    exact ParallelOrder.offset hw ht hy hz
  obtain ⟨v,hv⟩ := hb.parallel (by omega) ht hm h.add_right.distinct hx (Or.inr ho)
  obtain ⟨w,hw⟩ := hc.parallel (by omega) ht hm h.add_left.transpose.distinct hy (Or.inr ho)
  exact ⟨ho,v,w,hv,hw⟩

end Plane
end Orchard.Wiring

#print axioms Orchard.Wiring.parallel_sectors
