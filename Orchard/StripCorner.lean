import Orchard.OpenGrid

/-!
# The exceptional corner of a transversal

An entry shared with the transverse strip has only one possible
completion two steps back. A second eight-point grid rules out
a coincidence when there is a third column on the same side.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.Run.Valid
open OrchardPlane (Form)

variable {S : Finset Point} {p a z : Point} {d : Run} {k : ℕ} {F : Form ℝ}
  (h : d.Valid S p)
include h

private theorem rows_ne : p ≠ d.u ∧ p ≠ d.v ∧ d.u ≠ d.v := by
  have hn := h.five
  have hm := (h.middle 0 (by omega)).nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hm
  grind only

theorem prefix_large (hz : d.Prefix p F d.m) : 10 ≤ (zeroSet S F).card := by
  apply h.path.size.trans
  apply card_le_card
  intro x hx
  refine mem_zeroSet.mpr ⟨(erase_subset p S) (h.path.subset hx),?_⟩
  rcases partners_cases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  exacts [hz.left _ hi,hz.right _ hi]

set_option maxHeartbeats 900000 in
theorem no_corner (hi : k+4 < d.m)
    (hx : Regular S (d.q (k+1)) (d.r (k+4)) (d.q (k+2))) : False := by
  obtain ⟨F,hf,hu,hv⟩ := h.row_equation
  have hz : d.Prefix p F d.m :=
    ⟨hf.2.1,hu,hv,fun _ hj => hf.2.2 _ (q_mem hj),fun _ hj => hf.2.2 _ (r_mem hj)⟩
  have he : d.v = d.q k := by
    refine Regular.open_grid (h.plus k (by omega)) (h.central (k+4) hi).swap.swap_last
      (h.minus (k+2) (by omega)).swap.swap_last (h.plus (k+3) hi) hx
      (h.central k (by omega)).swap_last.swap ?_ hf.1 (h.prefix_large hz) ?_
    · have := h.rows_ne
      have := h.row_separation (i := (k+1)) (by omega)
      have := h.row_separation (i := k) (by omega)
      have := h.row_separation (i := (k+4)) (by omega)
      have := h.row_separation (i := (k+3)) (by omega)
      have := h.row_separation (i := (k+2)) (by omega)
      have := h.qr_ne (i := (k+1)) (j := k) (by omega) (by omega)
      have := h.q_ne (i := (k+1)) (j := (k+4)) (by omega) (by omega) (by omega)
      have := h.qr_ne (i := (k+1)) (j := (k+4)) (by omega) (by omega)
      have := h.qr_ne (i := (k+1)) (j := (k+3)) (by omega) (by omega)
      have := h.q_ne (i := (k+1)) (j := (k+2)) (by omega) (by omega) (by omega)
      have := h.qr_ne (i := (k+4)) (j := k) (by omega) (by omega)
      have := h.r_ne (i := k) (j := (k+4)) (by omega) (by omega) (by omega)
      have := h.r_ne (i := k) (j := (k+3)) (by omega) (by omega) (by omega)
      have := h.qr_ne (i := (k+2)) (j := k) (by omega) (by omega)
      have := h.qr_ne (i := (k+4)) (j := (k+4)) (by omega) (by omega)
      have := h.qr_ne (i := (k+4)) (j := (k+3)) (by omega) (by omega)
      have := h.q_ne (i := (k+2)) (j := (k+4)) (by omega) (by omega) (by omega)
      have := h.r_ne (i := (k+3)) (j := (k+4)) (by omega) (by omega) (by omega)
      have := h.qr_ne (i := (k+2)) (j := (k+4)) (by omega) (by omega)
      have := h.qr_ne (i := (k+2)) (j := (k+3)) (by omega) (by omega)
      simp only [rows,mem_insert,mem_singleton,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        List.nodup_nil,not_or] at *
      grind only
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hu,hz.left _ (by omega),hz.right _ (by omega),hz.left _ hi,hz.right _ hi,
      hz.pivot,hz.right _ (by omega),hz.left _ (by omega),hv]
  exact (h.row_separation (i := k) (by omega)).1 (by rw [← he]; simp [rows])

set_option maxHeartbeats 900000 in
theorem close_corner (hi : k+3 < d.m) (hf : F.full) (hz : d.Prefix p F d.m)
    (ha : ZeroAt F a) (hne : a ≠ d.q k)
    (hx : Regular S (d.q (k+1)) (d.r (k+3)) a)
    (hy : Regular S a (d.r (k+2)) z) : d.q k = z := by
  refine Regular.open_grid hx (h.plus (k+2) hi) (h.central k (by omega)).swap_last.swap
    (h.plus k (by omega)).swap (h.central (k+3) hi).swap_last.swap.swap_last
    hy ?_ hf (h.prefix_large hz) ?_
  · have hau : a ≠ d.u := by
      intro he
      rw [he] at hx
      exact h.r_ne hi (by omega) (by omega)
        (hx.swap_last.unique (h.plus k (by omega)).swap)
    have har : a ≠ d.r k := by
      intro he
      rw [he] at hx
      have he' := hx.swap_last.unique (h.plus k (by omega)).swap.swap_last
      exact (h.row_separation hi).2 (by rw [he']; simp [rows])
    have haq : a ≠ d.q (k+3) := by
      intro he
      rw [he] at hx
      have he' := hx.swap.swap_last.unique (h.central (k+3) hi).swap_last.swap.swap_last
      exact (h.central (k+1) (by omega)).pq he'.symm
    have hap : a ≠ p := by
      intro he
      rw [he] at hx
      exact h.q_ne (by omega) hi (by omega)
        (hx.swap.swap_last.unique (h.central (k+3) hi).swap_last.swap)
    have := h.rows_ne
    have := hx.pr
    have := hx.qr
    have := hy.pq
    have := h.row_separation (i := (k+1)) (by omega)
    have := h.row_separation (i := (k+3)) (by omega)
    have := h.row_separation (i := (k+2)) (by omega)
    have := h.row_separation (i := k) (by omega)
    have := h.qr_ne (i := (k+1)) (j := (k+3)) (by omega) (by omega)
    have := h.q_ne (i := (k+1)) (j := (k+3)) (by omega) (by omega) (by omega)
    have := h.qr_ne (i := (k+1)) (j := (k+2)) (by omega) (by omega)
    have := h.qr_ne (i := (k+1)) (j := k) (by omega) (by omega)
    have := h.q_ne (i := k) (j := (k+1)) (by omega) (by omega) (by omega)
    have := h.qr_ne (i := (k+3)) (j := (k+3)) (by omega) (by omega)
    have := h.r_ne (i := (k+2)) (j := (k+3)) (by omega) (by omega) (by omega)
    have := h.r_ne (i := k) (j := (k+3)) (by omega) (by omega) (by omega)
    have := h.qr_ne (i := k) (j := (k+3)) (by omega) (by omega)
    have := h.qr_ne (i := (k+3)) (j := (k+2)) (by omega) (by omega)
    have := h.qr_ne (i := (k+3)) (j := k) (by omega) (by omega)
    have := h.q_ne (i := k) (j := (k+3)) (by omega) (by omega) (by omega)
    have := h.r_ne (i := k) (j := (k+2)) (by omega) (by omega) (by omega)
    have := h.qr_ne (i := k) (j := (k+2)) (by omega) (by omega)
    have := h.qr_ne (i := k) (j := k) (by omega) (by omega)
    simp only [rows,mem_insert,mem_singleton,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or] at *
    grind only
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [hz.left _ (by omega),hz.right _ hi,ha,hz.up,hz.left _ hi,hz.right _ (by omega),
    hz.right _ (by omega),hz.pivot,hz.left _ (by omega)]

end Orchard.RealRows.Run.Valid

#print axioms Orchard.RealRows.Run.Valid.no_corner
#print axioms Orchard.RealRows.Run.Valid.close_corner
