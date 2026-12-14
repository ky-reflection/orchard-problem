import Orchard.DualFace

/-!
# Propagation along an ordered row of triangles

Crossing the two noncentral supports at a column gives the next
triangle. The intermediate triangle identifies the third lines at
the two apices. Crossing that common line gives the next row.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular Run)

structure Row (S : Finset Point) (m : ℕ) (p : Point) (q r : ℕ → Point)
    (A : ℕ → Finset Point) (d : ℕ) : Prop where
  central : ∀ i, i < m → Regular S p (q i) (r i)
  face : ∀ i, i+1 < m → Face S (A i) p (r i) (q (i+1))
  patch : ∀ i, i+1 < m → Patch S (A i) d
  step : ∀ i, i+2 < m → A (i+1) = flip (flip (A i) (q (i+1))) (r (i+1))

namespace Row

variable {S : Finset Point} {m d i : ℕ} {p u v : Point} {q r : ℕ → Point}
  {A : ℕ → Finset Point}

/-- The first triangle away from the central wall at column i+1. -/
def between (A : ℕ → Finset Point) (q : ℕ → Point) (i : ℕ) :=
  flip (A i) (q (i+1))

theorem across (h : Row S m p q r A (d+1)) (hs : Spans S) (hi : i+1 < m)
    (hu : Regular S u (q (i+1)) (r i)) :
    Face S (between A q i) (q (i+1)) (r (i+1)) u :=
  (h.face i hi).cycle.cycle.turn hs ((h.patch i hi).cross (h.face i hi).third).tri
    (h.central _ hi).swap hu.swap.swap_last

theorem equal (h : Row S m p q r A (d+1)) (hs : Spans S) (hi : i+2 < m)
    (hu : Regular S u (q (i+1)) (r i)) (hv : Regular S v (q (i+2)) (r (i+1))) :
    u = v := by
  have h₁ := h.across hs (by omega) hu
  have he : flip (A (i+1)) (r (i+1)) = between A q i := by
    rw [h.step i hi,flip_flip,between]
  have ht : Tri S (flip (A (i+1)) (r (i+1))) := he.symm ▸ h₁.tri
  have h₂ := (h.face (i+1) hi).cycle.swap.turn hs ht
    (h.central (i+1) (by omega)).swap_last.swap hv.swap_last.swap.swap_last
  rw [he] at h₂
  exact h₁.tri.unique h₁.first h₁.second h₁.pq h₁.third h₁.pr.symm h₁.qr.symm
    h₂.third h₂.qr.symm h₂.pr.symm

theorem fixed (h : Row S m p q r A (d+1)) (hs : Spans S) (hm : 2 ≤ m) :
    ∃ u, ∀ i, i+1 < m → Regular S u (q (i+1)) (r i) := by
  have hall i (hi : i+1 < m) : ∃ u, Regular S u (q (i+1)) (r i) := by
    have f := h.face i hi
    obtain ⟨u,hu⟩ := (h.patch i hi).regular f.third f.second f.qr.symm
    exact ⟨u,hu.swap_last.swap⟩
  obtain ⟨u,hu⟩ := hall 0 hm
  refine ⟨u,?_⟩
  intro i hi
  induction i with
  | zero => exact hu
  | succ i ih =>
    obtain ⟨v,hv⟩ := hall (i+1) hi
    rwa [h.equal hs hi (ih (by omega)) hv]

theorem reverseSide (h : Row S m p q r A (d+1)) (hs : Spans S) :
    Row S m p r q (fun i => flip (A i) p) d where
  central i hi := (h.central i hi).swap_last
  face i hi := (h.face i hi).turn hs ((h.patch i hi).cross (h.face i hi).first).tri
    (h.central i (by omega)).swap_last (h.central (i+1) hi)
  patch i hi := (h.patch i hi).cross (h.face i hi).first
  step i hi := by
    rw [h.step i hi,flip_comm _ _ p,flip_comm (A i) _ p,flip_comm _ (q (i+1)) (r (i+1))]

theorem next (h : Row S m p q r A (d+2)) (hs : Spans S)
    (hu : ∀ i, i+1 < m → Regular S u (q (i+1)) (r i)) :
    Row S (m-1) u (fun i => q (i+1)) r (fun i => flip (between A q i) u) d where
  central i hi := hu i (by omega)
  face i hi := by
    have h₁ := h.across hs (by omega) (hu i (by omega))
    have h₂ := (h.patch i (by omega)).cross (h.face i (by omega)).third
    exact h₁.cycle.cycle.turn hs (h₂.cross h₁.third).tri (hu i (by omega))
      (hu (i+1) (by omega)).swap_last
  patch i hi := by
    have h₁ := h.across hs (by omega) (hu i (by omega))
    exact ((h.patch i (by omega)).cross (h.face i (by omega)).third).cross h₁.third
  step i hi := by
    dsimp only [between]
    rw [h.step i (by omega),flip_comm _ _ u,flip_comm _ (r (i+1)) u,
      flip_comm _ (r (i+1)) (q (i+1+1))]

/-- Radius three suffices on the chosen side. Only radius one is
    needed on the opposite side to identify its first row. -/
theorem valid (h : Row S m p q r A 3) (hs : Spans S) (hm : 5 ≤ m)
    (hd : ∀ i j, i < m → j < m → i ≠ j → line p (q i) ≠ line p (q j)) :
    ∃ u v, (Run.mk m q r u v).Valid S p := by
  obtain ⟨u,hu⟩ := h.fixed hs (by omega)
  obtain ⟨v,hv⟩ := (h.reverseSide hs).fixed hs (by omega)
  obtain ⟨w,hw⟩ := (h.next hs hu).fixed hs (by omega)
  refine ⟨u,v,hm,h.central,hd,hu,hv,?_⟩
  intro i hi
  change i+4 < m at hi
  exact Or.inl ⟨w,hw i (by omega),hw (i+1) (by omega),hw (i+2) (by omega)⟩

end Row
end Orchard.Dual

#print axioms Orchard.Dual.Row.equal
#print axioms Orchard.Dual.Row.next
#print axioms Orchard.Dual.Row.valid
