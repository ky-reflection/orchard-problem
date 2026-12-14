import Orchard.WiringSchedule

/-!
# Changes in rank parity on a single wire

Charge a pair move negatively at one-based odd positions and positively
elsewhere. At each endpoint the horizontal direction of the other
endpoint times this charge is exactly the drop in rank parity. The
vertical direction gives the opposite change.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T B : Finset α} {R R' G : α → α → Prop} {v : ℕ → α}
  {X Y : α → ℝ} {i k d : ℕ} {a b : α}

def parity (T : Finset α) (R : α → α → Prop) (a : α) : ℤ :=
  ((T.filter fun b => R b a).card % 2 : ℕ)

def direction (X : α → ℝ) (a b : α) : ℤ :=
  if X a < X b then 1 else if X b < X a then -1 else 0

def charge (k : ℕ) : ℤ := if k % 2 = 0 then -1 else 1

def localFlow (X : α → ℝ) (B : Finset α) (a : α) : ℤ :=
  if a ∈ B then ∑ b ∈ B, direction X a b else 0

theorem direction_neg (X : α → ℝ) (a b : α) : direction (-X) a b = -direction X a b := by
  simp only [direction,Pi.neg_apply,neg_lt_neg_iff]
  split_ifs <;> grind

theorem Indexed.parity_eq (h : Indexed T R v) (hi : i < T.card) :
    parity T R (v i) = (i%2 : ℕ) := by
  have he : ((range T.card).filter fun j => j < i) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  have hc := h.relabel.filter_card (P := fun j => j < i) (Q := fun b => R b (v i))
    (fun _ hj => (h.order _ (mem_range.mp hj) _ hi).symm)
  rw [he,card_range] at hc
  rw [parity,← hc]

theorem Indexed.parity_after [DecidableEq α] (hv : Indexed T R v) (hi : i < T.card)
    (hr : Reversal T B R R' G) (hc : Consecutive T B v k d) :
    parity T R' (v i) = (mirror k d i % 2 : ℕ) := by
  simpa only [mirror_twice] using (hv.next hr hc).parity_eq (mirror_mem hc.bound hi)

theorem Indexed.parity_triple [DecidableEq α] (hv : Indexed T R v) (ha : a ∈ T)
    (hr : Reversal T B R R' G) (hc : Consecutive T B v k 3) :
    parity T R' a = parity T R a := by
  obtain ⟨i,hi,rfl⟩ := hv.onto _ ha
  rw [hv.parity_after hi hr hc,hv.parity_eq hi]
  unfold mirror
  split <;> omega

theorem Consecutive.two (hc : Consecutive T B v k 2)
    (hv : Indexed T R v) (hs : B ⊆ T) [DecidableEq α] :
    B = {v k,v (k+1)} := by
  have hb := hc.bound
  ext a
  rw [mem_insert,mem_singleton]
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := hv.onto _ (hs ha)
    have := (hc.interval _ hi).mp ha
    rcases (show i = k ∨ i = k+1 by omega) with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact (hc.interval _ (by omega)).mpr (by omega)
  exact (hc.interval _ (by omega)).mpr (by omega)

theorem flow_two [DecidableEq α] (he : X a < X b) :
    localFlow X {a,b} a = 1 ∧ localFlow X {a,b} b = -1 := by
  have hab : a ≠ b := fun e => he.ne (e ▸ rfl)
  simp [localFlow,direction,hab,he,he.not_gt]

theorem Indexed.parity_pair [DecidableEq α] (hv : Indexed T R v) (ha : a ∈ T)
    (hr : Reversal T B R R' (Before Y X)) (hc : Consecutive T B v k 2)
    (hm : Move T.card X Y v k 2) :
    parity T R a - parity T R' a = charge k * localFlow X B a ∧
    parity T R' a - parity T R a = charge k * localFlow Y B a := by
  have hh := hm.bound
  obtain ⟨i,hi,rfl⟩ := hv.onto _ ha
  rw [hv.parity_after hi hr hc,hv.parity_eq hi]
  obtain ⟨hx,hy⟩ := hm.reversed k (k+1) le_rfl (by omega) (by omega)
  have hf := flow_two hx
  have hg := flow_two hy
  rw [pair_comm] at hg
  by_cases h : v i ∈ B
  · obtain ⟨h₁,h₂⟩ := (hc.interval _ hi).mp h
    rw [hc.two hv hr.subset]
    rcases (show i = k ∨ i = k+1 by omega) with e|e
    · rw [e,hf.1,hg.2]
      unfold mirror charge
      split_ifs <;> omega
    rw [e,hf.2,hg.1]
    unfold mirror charge
    split_ifs <;> omega
  have he := mt (hc.interval _ hi).mpr h
  simp only [mirror,ite_eq_right he,localFlow,ite_eq_right h,mul_zero,sub_self,and_self]

end Orchard.Wiring

#print axioms Orchard.Wiring.Indexed.parity_pair
#print axioms Orchard.Wiring.Indexed.parity_triple
