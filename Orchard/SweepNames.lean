import Orchard.Sweep
import Orchard.DualRow

/-!
# Naming the partners of consecutive intersections

The direction at the right endpoint determines a side q of the first
triangle. Crossing that direction flips q and its mate r. Thus r is
a side in the next chamber. This names the two partners consistently
throughout an interval without presupposing their cyclic order.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p q r : Point} {l : Set Point} {d : ℕ}

theorem endpoint (h : Patch S A d) (hp : p ∈ sides S A) (hl : l ∈ lines S)
    (hpl : p ∈ l) (hx : ∃ x, Weak S A x ∧ ∀ t : Point, val t x = 0 ↔ t ∈ l) :
    ∃ q r, Regular S p q r ∧ line p q = l ∧ q ∈ sides S A := by
  obtain ⟨x,hw,he⟩ := hx
  obtain ⟨hi,hc⟩ := mem_lines.mp hl
  have hp' := mem_pointsOn.mpr ⟨sides_subset _ _ hp,hpl⟩
  have hm : 0 < ((pointsOn S l).erase p).card := by rw [card_erase_of_mem hp']; omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  obtain ⟨ha,hal⟩ := mem_pointsOn.mp ha
  obtain ⟨q,hq,hqp,hqx⟩ := second_side h.tri.1 hw ((he p).mpr hpl)
    ((he a).mpr hal) hne ha
  obtain ⟨r,hr⟩ := h.regular hp hq hqp.symm
  exact ⟨q,r,hr,(line_unique hi hpl ((he q).mp hqx) hqp.symm).symm,hq⟩

namespace Sweep

variable (w : Sweep S p) {i a b : ℕ}

theorem flip_pair (hi : i+2 < w.m) (hr : Regular S p q r)
    (hl : Orchard.line p q = w.L (i+1)) :
    w.A (i+1) = flip (flip (w.A i) q) r := by
  ext t
  by_cases ht : t ∈ S
  · by_cases hp : t = p
    · subst t
      rw [mem_flip hr.pr,mem_flip hr.pq]
      exact iff_of_true (w.fixed _ hi) (w.fixed i (by omega))
    rw [w.step i hi t ht hp,← hl,hr.mem_iff ht]
    by_cases hq : t = q
    · subst t; simp [mem_flip hr.qr]
    by_cases hr' : t = r
    · subst t; simp [mem_flip hr.qr.symm]
    simp only [hp,hq,hr',or_self,ite_false,mem_flip hq,mem_flip hr']
  · have hq : t ≠ q := fun he => ht (he.symm ▸ hr.q_mem)
    have hr' : t ≠ r := fun he => ht (he.symm ▸ hr.r_mem)
    rw [mem_flip hr',mem_flip hq]
    exact iff_of_false (fun h => ht ((mem_chambers.mp (w.wall _ hi).1).1 h))
      (fun h => ht ((mem_chambers.mp (w.wall i (by omega)).1).1 h))

theorem transport (hi : i+2 < w.m) (ht : Tri S (w.A i))
    (hq : q ∈ sides S (w.A i)) (hr : Regular S p q r)
    (hl : Orchard.line p q = w.L (i+1)) : r ∈ sides S (w.A (i+1)) := by
  rw [w.flip_pair hi hr hl]
  exact flip_side (ht.rotate hq (w.wall i (by omega)).2 hr.swap)

/-- The q side points to the preceding gap and r to the next gap. -/
def Named (a b i : ℕ) (q r : Point) : Prop :=
  Regular S p q r ∧ Orchard.line p q = w.L i ∧
  (a < i → q ∈ sides S (w.A (i-1))) ∧ (i+1 < b → r ∈ sides S (w.A i))

theorem name (hab : a+2 ≤ b) (hb : b ≤ w.m)
    (hh : ∀ j, a ≤ j → j+1 < b → Patch S (w.A j) d) (ha : a ≤ i) (hi : i < b) :
    ∃ q r, w.Named a b i q r := by
  rcases eq_or_lt_of_le ha with he | hlt
  · subst i
    have hi' : a+1 < w.m := by omega
    have hl := w.line a (by omega)
    obtain ⟨r,q,hr,he,hs⟩ := endpoint (hh a le_rfl (by omega)) (w.wall a hi').2
      hl.1 hl.2 (w.left a hi')
    have hq := line_unique (l := Orchard.line p r) ⟨p,r,hr.pq,rfl⟩ (left_mem_line _ _)
      (show q ∈ Orchard.line p r from hr.col) hr.pr
    exact ⟨q,r,hr.swap_last,hq.symm.trans he,fun h => (lt_irrefl _ h).elim,fun _ => hs⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have ht := hh j (by omega) hi
    have hl := w.line (j+1) (by omega)
    obtain ⟨q,r,hr,he,hs⟩ := endpoint ht (w.wall j (by omega)).2 hl.1 hl.2
      (w.right j (by omega))
    exact ⟨q,r,hr,he,fun _ => hs,fun _ => w.transport (by omega) ht.tri hs hr he⟩

end Sweep

end Orchard.Dual

#print axioms Orchard.Dual.endpoint
#print axioms Orchard.Dual.Sweep.flip_pair
#print axioms Orchard.Dual.Sweep.transport
#print axioms Orchard.Dual.Sweep.name
