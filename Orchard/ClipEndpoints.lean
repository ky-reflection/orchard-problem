import Orchard.ClipCentered

/-!
# The endpoint score is zero

A transverse score already requires an interior column on the first
strip. Its two extreme columns can therefore be removed before any
averaging or truncation.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {p x : Point} {d : Run} {F : Form ℝ} {i n : ℕ}

theorem CrossScore.flip (h : CrossScore S p x d n) : CrossScore S p x d.flip n := by
  intro hn
  obtain ⟨b,e,i,j,hh⟩ := h hn
  refine ⟨!b,e,i,j,?_⟩
  cases b <;> exact hh

theorem CrossScore.internal (h : CrossScore S p (d.q i) d n) (hv : d.Valid S p)
    (hi : i < d.m) (hn : n ≠ 0) : i ∈ Ico 1 (d.m-1) := by
  obtain ⟨b,e,j,k,hj,_⟩ := h hn
  cases b
  · have hb : j+2 < d.m := hj.bound
    have he : i = j+1 := by_contra fun hne =>
      hv.q_ne hi (j := j+1) (by omega) hne hj.partner.symm
    rw [mem_Ico]
    omega
  have hb : j+2 < d.m := hj.bound
  exact (hv.qr_ne hi (j := j+1) (by omega) hj.partner.symm).elim

namespace Run.Valid

variable (h : d.Valid S p)
include h

theorem sum_trim_eq (f : Point → ℕ) (T B t : ℕ)
    (hz : ∀ i, i < d.m → i ∉ Ico t (d.m-t) → f (d.q i) = 0 ∧ f (d.r i) = 0) :
    ∑ x ∈ d.partners, clipValue T B (f x) =
    ∑ i ∈ Ico t (d.m-t), (clipValue T B (f (d.q i)) + clipValue T B (f (d.r i))) := by
  rw [h.sum_partners (fun x => clipValue T B (f x))]
  symm
  apply sum_subset
  · intro i hi
    rw [mem_range]
    have := mem_Ico.mp hi
    omega
  intro i hi he
  obtain ⟨hq,hr⟩ := hz i (mem_range.mp hi) he
  simp [hq,hr,clipValue]

theorem sum_clipped_one (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, CrossScore S p x d (f x))
    (T B A : ℕ) (ha : (smoothSet S F).card ≤ A) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipTrim A d.m 1 T B := by
  have hz (i : ℕ) (hi : i < d.m) (ho : i ∉ Ico 1 (d.m-1)) :
      f (d.q i) = 0 ∧ f (d.r i) = 0 := by
    refine ⟨by_contra fun hq => ho ((he _ (Run.q_mem hi)).internal h hi hq),?_⟩
    have hh : CrossScore S p (d.flip.q i) d.flip (f (d.r i)) := (he _ (Run.r_mem hi)).flip
    exact by_contra fun hr => ho (hh.internal h.flip hi hr)
  rw [h.sum_trim_eq f T B 1 hz]
  exact h.sum_clipped_centered hs hf hl f he T B A ha 1

end Run.Valid
end Orchard.RealRows

#print axioms Orchard.RealRows.CrossScore.internal
#print axioms Orchard.RealRows.Run.Valid.sum_clipped_one
