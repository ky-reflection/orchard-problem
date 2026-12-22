import Orchard.StripCorner
import Orchard.StripCollision

/-!
# Joining the first three columns to a transverse equation

Start at an endpoint of one strip and use the orientation of the
other strip for which its following tip agrees with that endpoint.
The middle hexagon first puts all three columns on one cubic. The
outer point then follows either from regularity, from the open grid,
or from the two traced sectors in case of a coincidence.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {S : Finset Point} {p q w : Point} {F : Form ℝ} {d e : Run} {k : ℕ}

theorem Run.Prefix.on_region (h : d.Prefix p F d.m) {x : Point} (hx : x ∈ d.region p) :
    ZeroAt F x := by
  rcases mem_union.mp hx with ht|ht
  · rcases Run.partners_cases ht with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    exacts [h.left _ hi,h.right _ hi]
  simp only [Run.rows,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  exacts [h.pivot,h.up,h.down]

theorem Run.Valid.extend_three (h : d.Valid S p) (hz : d.Prefix p F 3)
    (hw : Run.OuterAt S d.q d.r 0 w) (hw' : ZeroAt F w) : d.Prefix p F d.m := by
  have hn := h.five
  have hq₃ := (h.shifted 0 (by omega) hw.1 hw.2.1).add_q hz.pivot hz.up hw'
    (hz.left 1 (by decide)) (hz.left 2 (by decide)) (hz.right 0 (by decide))
    (hz.right 1 (by decide)) (hz.right 2 (by decide))
  have hr₃ := (h.middle 1 (by omega)).add_r hz.down hz.pivot hz.up
    (hz.left 1 (by decide)) (hz.left 2 (by decide)) hq₃
    (hz.right 1 (by decide)) (hz.right 2 (by decide))
  refine h.propagate ⟨hz.pivot,hz.up,hz.down,?_,?_⟩
  · intro i hi
    by_cases he : i = 3
    · subst i; exact hq₃
    exact hz.left i (by omega)
  intro i hi
  by_cases he : i = 3
  · subst i; exact hr₃
  exact hz.right i (by omega)

theorem Run.Valid.initial_tip (h : d.Valid S p) (ht : d.Traced S p) (hq : d.q 0 = q) :
    Tip S p q (d.r 1) (d.q 1) d.v := by
  have hn := h.five
  rw [← hq]
  exact ⟨(ht 0 (by omega)).2,(h.central 1 (by omega)).swap_last,
    (h.minus 0 (by omega)).swap_last.swap.swap_last⟩

structure Joined (S : Finset Point) (p q : Point) (d e : Run) (k : ℕ) : Prop where
  mid : Interior S p q d (k+1)
  bound : k+4 < d.m
  valid : e.Valid S q
  traced : e.Traced S q
  start : e.q 0 = p
  tip : e.r 1 = d.r (k+3)

namespace Joined

variable (h : Joined S p q d e k)
include h

theorem right : e.v = d.q (k+3) ∧ e.q 1 = d.v := by
  have ht := (h.valid.initial_tip h.traced h.start).swap
  rw [h.tip] at ht
  exact ht.unique h.mid.after

theorem mate : e.r 0 = d.r (k+2) := by
  have ht := h.valid.central 0 (by have := h.valid.five; omega)
  rw [h.start] at ht
  exact ht.unique h.mid.regular.swap

theorem up : e.u = d.q (k+1) := by
  have ht := h.valid.plus 0 (by have := h.valid.five; omega)
  change Regular S e.u (e.q 1) (e.r 0) at ht
  rw [h.right.2,h.mate] at ht
  exact ht.swap.swap_last.unique (h.mid.valid.minus (k+1) (by have := h.bound; omega))

theorem other : e.r 2 = d.r (k+4) := by
  have ht := h.valid.minus 1 (by have := h.valid.five; omega)
  rw [h.right.1,h.right.2] at ht
  exact ht.swap_last.swap.unique (h.mid.valid.minus (k+3) h.bound).swap_last

theorem middle (hz : d.Prefix p F d.m) : e.Prefix q F 3 := by
  have hi := h.bound
  have he := h.valid.five
  have hq : ZeroAt F q := h.mid.partner ▸ hz.left (k+2) (by omega)
  have hu : ZeroAt F e.u := h.up ▸ hz.left (k+1) (by omega)
  have hv : ZeroAt F e.v := h.right.1 ▸ hz.left (k+3) (by omega)
  have h₀ : ZeroAt F (e.q 0) := by rw [h.start]; exact hz.pivot
  have h₁ : ZeroAt F (e.q 1) := by rw [h.right.2]; exact hz.down
  have g₀ : ZeroAt F (e.r 0) := by rw [h.mate]; exact hz.right _ (by omega)
  have g₁ : ZeroAt F (e.r 1) := by rw [h.tip]; exact hz.right _ (by omega)
  have g₂ : ZeroAt F (e.r 2) := by rw [h.other]; exact hz.right _ hi
  have h₂ := (h.valid.middle 0 (by omega)).add_q hv hq hu h₀ h₁ g₀ g₁ g₂
  refine ⟨hq,hu,hv,?_,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    exacts [h₀,h₁,h₂]
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  exacts [g₀,g₁,g₂]

theorem positive (hf : F.full) (hz : d.Prefix p F d.m)
    (hw : Run.OuterAt S e.q e.r 0 w) : ZeroAt F w := by
  have hi := h.bound
  have he := h.valid.five
  have ht : Regular S w (e.q 2) (e.r 0) := hw.1
  rw [h.mate] at ht
  by_cases hc : e.q 2 = d.q k
  · have ha : Dual.IsBase S q (e.q 2) (e.r 1) := (h.traced 1 (by omega)).1
    have hb := h.valid.central 2 (by omega)
    rw [hc,h.tip,← h.mid.partner] at ha
    rw [hc,h.other,← h.mid.partner] at hb
    rw [hc] at ht
    exact hz.on_region (h.mid.valid.collision h.mid.traced hi ha hb ht.swap)
  have hx := h.valid.plus 1 (by omega)
  rw [h.up,h.tip] at hx
  have he' := h.mid.valid.close_corner (by omega : k+3 < d.m) hf hz
    ((h.middle hz).left 2 (by decide)) hc hx.swap_last ht.swap.swap_last
  rw [← he']
  exact hz.left _ (by omega)

theorem negative (hz : d.Prefix p F d.m)
    (hw : Run.OuterAt S e.r e.q 0 w) : ZeroAt F w := by
  have ht : Regular S w (e.r 2) (e.q 0) := hw.1
  rw [h.start,h.other] at ht
  have he := ht.swap_last.swap.swap_last.unique (h.mid.valid.central (k+4) h.bound).swap_last
  rw [he]
  exact hz.left _ h.bound

theorem shared (hf : F.full) (hz : d.Prefix p F d.m) : Supports q e.partners F := by
  have he := h.valid.five
  rcases h.valid.outer 0 (by omega) with ⟨w,hw⟩|⟨w,hw⟩
  · exact (h.valid.extend_three (h.middle hz) hw (h.positive hf hz hw)).supports hf
  have hh := (h.valid.flip.extend_three (h.middle hz).flip hw (h.negative hz hw)).supports hf
  rwa [Run.partners_flip] at hh

end Joined
end Orchard.RealRows

#print axioms Orchard.RealRows.Joined.shared
