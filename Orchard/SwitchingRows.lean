import Orchard.SweepGate

/-!
# One-sided propagation with a changing choice of side

Only the two middle gaps of each five-column window need good apices
on a common side. Those two apices give the three consecutive outer
triangles and the two triangles between them. The next window may
use the other side, since the first rows on both sides are fixed.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual
open RealRows (Regular Run)

def Apex (S A : Finset Point) (p : Point) : Prop :=
  ∀ x y u, Face S A p x y → Regular S x y u →
    Good S (flip (flip A x) u) ∧ Tri S (flip (flip (flip A x) u) y)

def CommonSide (S A B : Finset Point) (p : Point) : Prop :=
  (Apex S A p ∧ Apex S B p) ∨
  (Apex S (flip A p) p ∧ Apex S (flip B p) p)

namespace Row

variable {S : Finset Point} {p u : Point} {m i : ℕ}
  {q r : ℕ → Point} {A : ℕ → Finset Point}

/-- One good apex controls the adjacent outer sectors and the sector
    between them. Both of its side labels are used here. -/
theorem apex_turn (h : Row S m p q r A 0) (hi : i+2 < m)
    (hu : Regular S u (q (i+2)) (r (i+1))) (ha : Apex S (A (i+1)) p) :
    Good S (flip (between A q i) u) ∧ Good S (flip (between A q (i+1)) u) ∧
      Tri S (flip (flip (between A q i) u) (q (i+2))) := by
  have f := h.face (i+1) hi
  have hl := ha _ _ _ f hu.swap_last.swap.swap_last
  have hr := ha _ _ _ f.swap hu.swap.swap_last
  have he : flip (A (i+1)) (r (i+1)) = between A q i := by
    rw [h.step i hi,flip_flip,between]
  rw [he] at hl
  exact ⟨hl.1,hr.1,hl.2⟩

theorem outer_window (h : Row S m p q r A 0) (hs : Spans S)
    (hu : ∀ j, j+1 < m → Regular S u (q (j+1)) (r j))
    (ht : ∀ j, j+2 < m → Tri S (between A q j))
    (hi : i+4 < m) (ha : Apex S (A (i+1)) p) (hb : Apex S (A (i+2)) p) :
    Run.Outer S q r i := by
  let C := fun j => flip (between A q j) u
  obtain ⟨h₀,h₁,ht₀⟩ := h.apex_turn (i := i) (by omega) (hu (i+1) (by omega)) ha
  obtain ⟨_,h₂,ht₁⟩ := h.apex_turn (i := i+1) (by omega) (hu (i+2) (by omega)) hb
  have hg (j : ℕ) (hj : j+1 < 4) : Good S (C (i+j)) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    exacts [h₀,h₁,h₂]
  have ho : Row S 4 u (fun j => q (i+j+1)) (fun j => r (i+j)) (fun j => C (i+j)) 0 := by
    refine ⟨fun j hj => hu (i+j) (by omega),?_,hg,?_⟩
    · intro j hj
      have f := h.across_at hs (by omega) (hu (i+j) (by omega)) (ht (i+j) (by omega))
      exact f.cycle.cycle.turn hs (hg j hj).1 (hu (i+j) (by omega))
        (hu (i+j+1) (by omega)).swap_last
    · intro j hj
      dsimp only [C,between]
      rw [← Nat.add_assoc,h.step (i+j) (by omega),flip_comm _ _ u,
        flip_comm _ (r (i+j+1)) u,flip_comm _ (r (i+j+1)) (q (i+j+1+1))]
  obtain ⟨w,hw⟩ := ho.fixed_at hs (by decide) (by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    exacts [ht₀,ht₁])
  exact ⟨w,hw 0 (by decide),hw 1 (by decide),hw 2 (by decide)⟩

/-- No outer test is required in the first and last gaps. There is
    no right turn after the last gap. -/
theorem valid_switch (h : Row S m p q r A 0) (hs : Spans S) (hm : 5 ≤ m)
    (hd : ∀ i j, i < m → j < m → i ≠ j → line p (q i) ≠ line p (q j))
    (hg : ∀ i, i+1 < m → Good S (flip (A i) p))
    (ht : ∀ i, i+2 < m → RightTri S (A i) p (line p (q (i+1))) ∧
      RightTri S (flip (A i) p) p (line p (q (i+1))))
    (ha : ∀ i, i+4 < m → CommonSide S (A (i+1)) (A (i+2)) p) :
    ∃ u v, (Run.mk m q r u v).Valid S p := by
  have hR := h.reverse_at hs hg
  have ht₁ (j : ℕ) (hj : j+2 < m) : Tri S (between A q j) := by
    have f := h.face j (by omega)
    exact (ht j hj).1 _ f.third f.pr.symm (right_mem_line _ _)
  have ht₂ (j : ℕ) (hj : j+2 < m) :
      Tri S (between (fun i => flip (A i) p) r j) := by
    have f := hR.face j (by omega)
    exact (ht j hj).2 _ f.third f.pr.symm (h.central (j+1) (by omega)).col
  obtain ⟨u,hu⟩ := h.fixed_at hs (by omega) ht₁
  obtain ⟨v,hv⟩ := hR.fixed_at hs (by omega) ht₂
  refine ⟨u,v,hm,h.central,hd,hu,hv,?_⟩
  intro i hi
  change i+4 < m at hi
  rcases ha i hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl (h.outer_window hs hu ht₁ hi h₁ h₂)
  · exact Or.inr (hR.outer_window hs hv ht₂ hi h₁ h₂)

end Row
end Orchard.Dual

#print axioms Orchard.Dual.Row.apex_turn
#print axioms Orchard.Dual.Row.outer_window
#print axioms Orchard.Dual.Row.valid_switch
