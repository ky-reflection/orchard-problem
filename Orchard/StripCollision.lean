import Orchard.StripSector

/-!
# The degenerate third column of a transversal

The regular lines in the two strips identify all vertices of the
two triangles used for the sign comparison. An additional original
at this corner already belongs to the central strip.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

variable {S W : Finset Point} {p q r w : Point} {d : Run} {i j k : ℕ}

theorem Regular.closed (h : Regular S p q r) (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (hw : w ∈ S) (hm : w ∈ line p q) : w ∈ W := by
  rcases (h.mem_iff hw).mp hm with rfl|rfl|rfl
  exacts [hp,hq,hr]

namespace Run.Valid

variable (h : d.Valid S p)
include h

theorem off_right (hi : i < d.m) (hj : j < d.m) (hne : i ≠ j) :
    d.r j ∉ line p (d.q i) := by
  intro hh
  exact h.distinct i j hi hj hne ((line_unique (h.central i hi).isLine
    (left_mem_line _ _) hh (h.central j hj).pr).trans (h.direction hj).symm)

theorem off_left (hi : i < d.m) (hj : j < d.m) (hne : i ≠ j) :
    d.q j ∉ line p (d.q i) := by
  rw [h.direction hi]
  exact h.flip.off_right hi hj hne

theorem collision (ht : d.Traced S p) (hi : k+4 < d.m)
    (he : Dual.IsBase S (d.q (k+2)) (d.q k) (d.r (k+3)))
    (hc : Regular S (d.q (k+2)) (d.q k) (d.r (k+4)))
    (hw : Regular S (d.q k) w (d.r (k+2))) : w ∈ d.region p := by
  have hq (i : ℕ) (hi : i < d.m) : d.q i ∈ d.region p := mem_union_left _ (q_mem hi)
  have hr (i : ℕ) (hi : i < d.m) : d.r i ∈ d.region p := mem_union_left _ (r_mem hi)
  have hp : p ∈ d.region p := mem_union_right _ (by simp [rows])
  have hv : d.v ∈ d.region p := mem_union_right _ (by simp [rows])
  have hc₀ := h.central (k+2) (by omega)
  have hc₁ := h.central (k+1) (by omega)
  have hc₂ := h.central k (by omega)
  have hz := (h.minus (k+2) (by omega)).swap_last.swap.swap_last
  have ht' := h.central (k+3) (by omega)
  by_contra hn
  have hmn {x y z : Point} (ha : Regular S x y z)
      (hx : x ∈ d.region p) (hy : y ∈ d.region p) (hz : z ∈ d.region p) :
      w ∉ line x y := fun he => hn (ha.closed hx hy hz hw.q_mem he)
  have h₁ : d.r (k+2) ∉ line (d.q (k+2)) (d.r (k+3)) := by
    rw [hz.mem_iff hc₀.r_mem]
    exact not_or.mpr ⟨hc₀.qr.symm,not_or.mpr
      ⟨h.r_ne (by omega) (by omega) (by omega),fun h' =>
        (h.row_separation (i := k+2) (by omega)).2 (by rw [h']; simp [rows])⟩⟩
  have h₂ : d.r (k+2) ∉ line (d.q (k+2)) (d.q k) := by
    rw [hc.mem_iff hc₀.r_mem]
    exact not_or.mpr ⟨hc₀.qr.symm,not_or.mpr ⟨hw.pr.symm,
      h.r_ne (by omega) hi (by omega)⟩⟩
  have h₃ : d.q k ∉ line (d.q (k+2)) (d.r (k+3)) := by
    rw [hz.mem_iff hc₂.q_mem]
    exact not_or.mpr ⟨hc.pq.symm,not_or.mpr
      ⟨h.qr_ne (by omega) (by omega),fun h' =>
        (h.row_separation (i := k) (by omega)).1 (by rw [h']; simp [rows])⟩⟩
  have hx := Dual.Agree.crossed hc₀ hc₁ hw (ht (k+2) (by omega)).2 he
    (ht (k+1) (by omega)).2 (ht k (by omega)).2 ht'.r_mem
    (h.off_right (by omega) (by omega) (by omega))
    (h.off_right (by omega) (by omega) (by omega))
    (h.off_right (by omega) (by omega) (by omega))
    (h.off_left (by omega) (by omega) (by omega))
    (hmn hc₀ hp (hq _ (by omega)) (hr _ (by omega)))
    (hmn hc₂ hp (hq _ (by omega)) (hr _ (by omega)))
    (hmn hz (hq _ (by omega)) (hr _ (by omega)) hv)
    (hmn hc (hq _ (by omega)) (hq _ (by omega)) (hr _ hi)) h₁ h₂ h₃
  exact hn (hc₁.closed hp (hq _ (by omega)) (hr _ (by omega)) hw.q_mem hx)

end Run.Valid
end Orchard.RealRows

#print axioms Orchard.RealRows.Run.Valid.collision
