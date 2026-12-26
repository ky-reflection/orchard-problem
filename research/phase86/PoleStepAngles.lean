import research.phase86.PoleStepHex
import research.phase86.AnchorPlane
/-! Actual order, with no synthetic sorting of lattice rows. -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset Anchor PoleStep
open scoped Classical
noncomputable section
variable {S A : Finset Point} {p q r t : Point} {τ : ℝ}

theorem weak_scale (hs : Spans S) (h : Touches S A (line p q)) (ne : p ≠ q) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t ∈ S, 0 ≤ (if t ∈ A then 1 else (-1:ℝ))*a*val t (cross p q) := by
  rcases h.ray hs ne with h|h
  · refine ⟨1,one_ne_zero,fun t ht => ?_⟩
    have hw := h t ht
    by_cases e : t ∈ A <;> simpa [signed,e] using hw
  · refine ⟨-1,by norm_num,fun t ht => ?_⟩
    have hw := h t ht
    by_cases e : t ∈ A <;> simpa [signed,e] using hw

theorem slope_det (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (ht : t ∈ S.erase p) :
    (slope τ p t - slope τ p q) * (offset τ p t * offset τ p q) = val t (cross p q) := by
  have n₁ := cut p hp t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
  have n₂ := cut p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  unfold slope
  rw [div_sub_div _ _ n₁ n₂,div_mul_cancel₀ _ (mul_ne_zero n₁ n₂),val_cross]
  unfold offset
  ring

theorem adjacent_face (cut : Cut S τ) (hs : Spans S) (f : Face S A p q r) :
    Neighbors (columns S τ p) (slope τ p q) (slope τ p r) := by
  have hp := sides_subset _ _ f.first
  have hq := mem_erase.mpr ⟨f.pq.symm,sides_subset _ _ f.second⟩
  have hr := mem_erase.mpr ⟨f.pr.symm,sides_subset _ _ f.third⟩
  have ne : slope τ p q ≠ slope τ p r := by
    intro e
    apply f.outside hs
    rw [(point_line cut hp hq hr).mp e]
    exact right_mem_line _ _
  refine ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hr,ne,?_⟩
  obtain ⟨a,an,ha⟩ := weak_scale hs (f.tri.touches f.first f.second f.pq) f.pq
  obtain ⟨b,bn,hb⟩ := weak_scale hs (f.tri.touches f.first f.third f.pr) f.pr
  let c := a*b*offset τ p q*offset τ p r
  have cn : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero an bn)
    (cut p hp q (mem_erase.mp hq).2 f.pq)) (cut p hp r (mem_erase.mp hr).2 f.pr)
  have aux (x : ℝ) (hx : x ∈ columns S τ p) :
      0 ≤ c*((x-slope τ p q)*(x-slope τ p r)) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have hn := cut p hp t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
    have i := mul_nonneg (ha t (mem_erase.mp ht).2) (hb t (mem_erase.mp ht).2)
    rw [← slope_det cut hp hq ht,← slope_det cut hp hr ht] at i
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hn)
    unfold c
    split at i <;> convert i using 1 <;> ring
  rcases lt_or_gt_of_ne cn with hn|hn
  · right
    intro x hx
    exact nonpos_of_mul_nonneg_right (aux _ hx) hn
  · left
    intro x hx
    exact nonneg_of_mul_nonneg_right (aux _ hx) hn

theorem adjacent_base (cut : Cut S τ) (hs : Spans S)
    (base : IsBase S p q r) (reg : Regular S p t r) :
    Neighbors (columns S τ p) (slope τ p q) (slope τ p t) := by
  obtain ⟨_,f⟩ := base
  have he : line p t = line p r :=
    line_unique reg.isLine (left_mem_line _ _) reg.col reg.pr
  rw [(point_line cut reg.p_mem (mem_erase.mpr ⟨reg.pq.symm,reg.q_mem⟩)
    (mem_erase.mpr ⟨reg.pr.symm,reg.r_mem⟩)).mpr he]
  exact adjacent_face cut hs f

namespace Hex
variable {h : ℕ} (H : Hex S h)

theorem p_gap (cut : Cut S τ) (span : Spans S) {i : ℤ}
    (hi : Within h i) (hj : Within h (i+1)) :
    Neighbors (columns S τ (H.P 0)) (slope τ (H.P 0) (H.Q i))
      (slope τ (H.P 0) (H.Q (i+1))) := by
  have base := (H.faces (zero h) hi hj (by simpa using hi) (by simpa using hj)).2
  have e := H.cell (zero h) hj (by simpa using hj)
  rw [zero_add] at base e
  exact adjacent_base cut span base e

theorem q_gap (cut : Cut S τ) (span : Spans S) (hh : 1 ≤ h) {i : ℤ}
    (hi : Within h i) (hj : Within h (i+1)) :
    Neighbors (columns S τ (H.Q 0)) (slope τ (H.Q 0) (H.P i))
      (slope τ (H.Q 0) (H.P (i+1))) := by
  have base := (H.faces hi (zero h) (by omega) (by simpa using hi) (by simpa using hj)).2
  have e := (H.cell hj (zero h) (by simpa using hj)).swap
  rw [add_zero] at base e
  exact adjacent_base cut span base.swap e

theorem r_gap (cut : Cut S τ) (span : Spans S) (_hh : 1 ≤ h) {i : ℤ}
    (hi : Within h i) (hj : Within h (i+1)) :
    Neighbors (columns S τ (H.R 0)) (slope τ (H.R 0) (H.P i))
      (slope τ (H.R 0) (H.P (i+1))) := by
  have base := (H.faces (j := -(i+1)) hj (by omega) (by omega) (by omega) (by omega)).1
  have e := H.cell (j := -i) hi (by omega) (by omega)
  rw [show -(i+1)+1 = -i by omega,add_neg_cancel] at base
  rw [add_neg_cancel] at e
  obtain ⟨a,fa⟩ := base
  exact (adjacent_base cut span ⟨a,fa.cycle.cycle⟩ e.swap_last.swap).symm

end Hex

#print axioms weak_scale
#print axioms slope_det
#print axioms adjacent_face
#print axioms adjacent_base
#print axioms Hex.p_gap
#print axioms Hex.q_gap
#print axioms Hex.r_gap
end
end OrchardAudit86.Weave
