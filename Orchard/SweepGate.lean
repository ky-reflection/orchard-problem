import Orchard.DualRow

/-!
# Local tests for a gap with a named right endpoint

There is a central chamber on each side of the wall p. For each of
them only the turn at the right endpoint occurs in the forward row
construction. On the chosen side one further turn, across the first
row through the apex, supplies the next row of triangles.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual
open RealRows (Regular)

def RightTri (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ x ∈ sides S A, x ≠ p → x ∈ l → Tri S (flip A x)

def OuterStep (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ x ∈ sides S A, x ≠ p → x ∈ l → ∀ y ∈ sides S A, y ≠ p → y ≠ x →
    ∀ u, Regular S x y u →
      let C := flip (flip A x) u
      Good S C ∧ ∀ z ∈ sides S C, z ≠ u → z ≠ y → Tri S (flip C z)

def Gate (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  Good S A ∧ Good S (flip A p) ∧ RightTri S A p l ∧
    RightTri S (flip A p) p l ∧ OuterStep S A p l

namespace Row

variable {S : Finset Point} {m i : ℕ} {p u v : Point} {q r : ℕ → Point}
  {A : ℕ → Finset Point}

theorem across_at (h : Row S m p q r A 0) (hs : Spans S) (hi : i+1 < m)
    (hu : Regular S u (q (i+1)) (r i)) (ht : Tri S (between A q i)) :
    Face S (between A q i) (q (i+1)) (r (i+1)) u :=
  (h.face i hi).cycle.cycle.turn hs ht (h.central _ hi).swap hu.swap.swap_last

theorem equal_at (h : Row S m p q r A 0) (hs : Spans S) (hi : i+2 < m)
    (hu : Regular S u (q (i+1)) (r i)) (hv : Regular S v (q (i+2)) (r (i+1)))
    (ht : Tri S (between A q i)) : u = v := by
  have h₁ := h.across_at hs (by omega) hu ht
  have he : flip (A (i+1)) (r (i+1)) = between A q i := by
    rw [h.step i hi,flip_flip,between]
  have h₂ := (h.face (i+1) hi).cycle.swap.turn hs (he.symm ▸ ht)
    (h.central (i+1) (by omega)).swap_last.swap hv.swap_last.swap.swap_last
  rw [he] at h₂
  exact ht.unique h₁.first h₁.second h₁.pq h₁.third h₁.pr.symm h₁.qr.symm
    h₂.third h₂.qr.symm h₂.pr.symm

theorem fixed_at (h : Row S m p q r A 0) (hs : Spans S) (hm : 2 ≤ m)
    (ht : ∀ i, i+2 < m → Tri S (between A q i)) :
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
    rwa [h.equal_at hs hi (ih (by omega)) hv (ht i hi)]

theorem reverse_at (h : Row S m p q r A 0) (hs : Spans S)
    (hg : ∀ i, i+1 < m → Good S (flip (A i) p)) :
    Row S m p r q (fun i => flip (A i) p) 0 where
  central i hi := (h.central i hi).swap_last
  face i hi := (h.face i hi).turn hs (hg i hi).1
    (h.central i (by omega)).swap_last (h.central (i+1) hi)
  patch := hg
  step i hi := by
    rw [h.step i hi,flip_comm _ _ p,flip_comm (A i) _ p,flip_comm _ (q (i+1)) (r (i+1))]

theorem next_at (h : Row S m p q r A 0) (hs : Spans S)
    (hu : ∀ i, i+1 < m → Regular S u (q (i+1)) (r i))
    (ht : ∀ i, i+2 < m → Tri S (between A q i))
    (hg : ∀ i, i+2 < m → Good S (flip (between A q i) u)) :
    Row S (m-1) u (fun i => q (i+1)) r (fun i => flip (between A q i) u) 0 where
  central i hi := hu i (by omega)
  face i hi := by
    have h₁ := h.across_at hs (by omega) (hu i (by omega)) (ht i (by omega))
    exact h₁.cycle.cycle.turn hs (hg i (by omega)).1 (hu i (by omega))
      (hu (i+1) (by omega)).swap_last
  patch i hi := hg i (by omega)
  step i hi := by
    dsimp only [between]
    rw [h.step i (by omega),flip_comm _ _ u,flip_comm _ (r (i+1)) u,
      flip_comm _ (r (i+1)) (q (i+1+1))]

end Row
end Orchard.Dual

#print axioms Orchard.Dual.Row.fixed_at
#print axioms Orchard.Dual.Row.next_at
