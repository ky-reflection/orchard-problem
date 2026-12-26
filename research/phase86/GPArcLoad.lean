import research.phase86.GPArcData
import Mathlib.Order.Interval.Finset.Nat

/-! Phase 8.6, short arcs. Each large change of rank is charged to
    increasing variation. Cheap arcs pay by their endpoint bucket or
    their time in a band surrounding the current sample. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

variable {ι κ : Type*} [DecidableEq κ]

theorem pay (U : Finset ι) (T : Finset κ) (f : ι → κ) (cap : κ → ℕ)
    (sub : ∀ e ∈ U, f e ∈ T)
    (hc : ∀ z ∈ T, (U.filter fun e => f e = z).card ≤ cap z) :
    U.card ≤ ∑ z ∈ T, cap z := by
  have h := sum_fiberwise_of_maps_to sub (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  rw [← h]
  exact sum_le_sum hc

theorem pay_const (U : Finset ι) (T : Finset κ) (f : ι → κ) (K : ℕ)
    (sub : ∀ e ∈ U, f e ∈ T)
    (hc : ∀ z ∈ T, (U.filter fun e => f e = z).card ≤ K) :
    U.card ≤ T.card * K := by
  simpa using pay U T f (fun _ => K) sub hc

variable {F : Finset (Finset Point)} {n v l M A P : ℕ}
variable {w : ParamRanking F n v l M} {a : Family ι}

def stamps (w : ParamRanking F n v l M) (a : Family ι) (e : ι) :=
  Ico (w.variation (a.track e) (a.left e)) (w.variation (a.track e) (a.right e))

def shifts (w : ParamRanking F n v l M) (a : Family ι) (B : ℕ) :=
  a.arcs.filter (fun e => B ≤ (stamps w a e).card)

namespace Witness
variable (h : Witness w a A P)
include h

theorem variation_load (c : ℕ) (hc : c ∈ w.tracks) (t : ℕ) :
    (a.arcs.filter (fun e => a.track e = c ∧ t ∈ stamps w a e)).card ≤ A := by
  let U := a.arcs.filter (fun e => a.track e = c ∧ t ∈ stamps w a e)
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz,hl⟩ := exists_min_image U a.right hn
    obtain ⟨_,hz',ht⟩ := mem_filter.mp hz
    unfold stamps at ht
    rw [hz'] at ht
    have hu := (mem_Ico.mp ht).2
    apply le_trans _ (h.load c (a.right z))
    apply card_le_card
    intro e he
    have hle := hl e he
    obtain ⟨he,hc',hs⟩ := mem_filter.mp he
    unfold stamps at hs
    rw [hc'] at hs
    have hv := (mem_Ico.mp hs).1
    exact mem_filter.mpr ⟨he,hc',le_of_not_gt fun hlt =>
      hu.not_ge ((w.mono c hc hlt.le).trans hv), hle⟩
  · change U.card ≤ A
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; exact Nat.zero_le _

theorem variation_cost (c : ℕ) (hc : c ∈ w.tracks) :
    ∑ e ∈ a.arcs.filter (fun e => a.track e = c), (stamps w a e).card ≤
      w.variation c n * A := by
  let U := a.arcs.filter (fun e => a.track e = c)
  have sub (e : ι) (he : e ∈ U) : stamps w a e ⊆ range (w.variation c n) := by
    obtain ⟨ha,he⟩ := mem_filter.mp he
    intro t ht
    unfold stamps at ht
    rw [he] at ht
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le (w.mono c hc (h.last e ha).1.le))
  rw [Rich.count_hits U _ _ sub]
  have cost (t) (_ : t ∈ range (w.variation c n)) :
      (U.filter fun e => t ∈ stamps w a e).card ≤ A := by
    unfold U
    rw [filter_filter]
    exact h.variation_load c hc t
  simpa using sum_le_sum cost

theorem total_variation :
    (∑ e ∈ a.arcs, (stamps w a e).card) ≤ M*A := by
  rw [← sum_fiberwise_of_maps_to h.valid]
  have hc := sum_le_sum h.variation_cost
  rw [← sum_mul] at hc
  exact hc.trans (Nat.mul_le_mul_right A w.total_var)

theorem shifted (B : ℕ) : (shifts w a B).card * B ≤ M*A := by
  have z := sum_le_sum (s := shifts w a B) (f := fun _ => B)
    (g := fun e => (stamps w a e).card) (fun _ he => (mem_filter.mp he).2)
  rw [sum_const,smul_eq_mul] at z
  exact z.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans h.total_variation)

end Witness
#print axioms pay
#print axioms pay_const
#print axioms Witness.variation_load
#print axioms Witness.variation_cost
#print axioms Witness.total_variation
#print axioms Witness.shifted
end
end OrchardAudit86.GP.Arc
