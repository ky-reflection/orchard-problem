import research.phase86.PoleStepTiltOrder
/-! Every local three-axis hexagon supplies a genuine radius-two disk in
the common chart, in any cyclic orientation. -/
open Finset Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open GP GP.Local Anchor PoleStep
open scoped Classical
noncomputable section
variable {S : Finset Point} {τ ε : ℝ} {n : ℕ}

namespace Triple
variable (G : Triple S n)

def base := line (G.P 0) (G.Q 0)
theorem reg : Regular S (G.P 0) (G.Q 0) (G.R 0) :=
  G.cell (zero _) (zero _) (zero _) (by decide)
theorem base_mem : G.base ∈ lines S := true_line G.reg
theorem rotate_base : G.rotate.base = G.base :=
  (line_unique G.reg.isLine (right_mem_line _ _) G.reg.col G.reg.qr).symm
theorem p_axis : G.axisP ∈ lines S :=
  mem_lines.mpr ⟨G.p.1,le_trans (by decide) G.p.2.1⟩
theorem q_axis : G.axisQ ∈ lines S := G.rotate.p_axis
theorem r_axis : G.axisR ∈ lines S := G.rotate.rotate.p_axis
theorem inP {i : ℤ} (hi : Within n i) : G.P i ∈ S :=
  (G.cell hi (zero _) (k := -i) (by omega) (by omega)).p_mem
theorem inQ {i : ℤ} (hi : Within n i) : G.Q i ∈ S := G.rotate.inP hi
theorem inR {i : ℤ} (hi : Within n i) : G.R i ∈ S := G.rotate.rotate.inP hi

def ticket (τ ε : ℝ) := (G.P 0,Tilted.loc τ ε G.axisP)

variable {L : Set Point}
def disk (H : Tilted S τ ε) (span : Spans S) (hn : 2 ≤ n)
    (hl : G.base = L) :
    Disk H.sweep (G.ticket τ ε) (Tilted.loc τ ε L) (Tilted.loc τ ε G.axisQ)
      (Tilted.loc τ ε G.axisR) where
  p := G.P
  q := G.Q
  r := G.R
  zero := rfl
  xz := fun e => G.axes.distinct.2.2.symm
    (H.distinct G.p_axis G.r_axis (congrArg Prod.fst e))
  p_mem i hi := H.label_mem G.p_axis (G.inP (by omega)) (G.p.2.2 _ (by omega))
  q_mem i hi := H.label_mem G.q_axis (G.inQ (by omega)) (G.q.2.2 _ (by omega))
  r_mem i hi := H.label_mem G.r_axis (G.inR (by omega)) (G.r.2.2 _ (by omega))
  p_inj i j hi hj e := by
    by_contra h
    exact G.pn (by omega) (by omega) h e
  q_ne := G.qn (by omega) (by omega) (by omega)
  q_off i hi := ⟨H.label_off G.p_axis (G.inQ (by omega))
    (G.axes.q_off (i := i) (by omega)).1,
    H.label_off G.r_axis (G.inQ (by omega)) (G.axes.q_off (i := i) (by omega)).2⟩
  r_off i hi := H.label_off G.p_axis (G.inR (by omega)) (by
    have he := (G.axes.r_off (i := -i) (by omega)).1
    change G.R (- -i) ∉ G.axisP at he
    rwa [neg_neg] at he)
  middle := by rw [← hl]; exact H.true_column G.reg
  triple i j hi hj hk := ⟨_,H.true_column (G.cell (by omega) (by omega) (by omega) (by omega))⟩
  adjacent i h₁ h₂ :=
    H.direction_gap G.reg.q_mem (mem_erase.mpr ⟨G.pq (by omega) (zero _),G.inP (by omega)⟩)
      (mem_erase.mpr ⟨G.pq (by omega) (zero _),G.inP (by omega)⟩)
      (G.hex.q_gap H.cut span (by omega) (by omega) (by omega))

theorem long (H : Tilted S τ ε) (span : Spans S) (hn : 2 ≤ n)
    (hl : G.base = L) :
    (∀ i ∈ range n, (G.disk H span hn hl).p i ∈
        H.sweep.hits (G.ticket τ ε).2.1 (G.ticket τ ε).2.2) ∧
    (∀ i ∈ range n, ∀ j ∈ range n,
      (G.disk H span hn hl).p i = (G.disk H span hn hl).p j → i = j) := by
  constructor
  · intro i hi
    have k : Within n i := by have := mem_range.mp hi; omega
    exact H.label_mem G.p_axis (G.inP k) (G.p.2.2 _ k)
  intro i hi j hj h
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  by_contra ne
  exact G.pn (i := i) (j := j) (by omega) (by omega) (by omega) h

end Triple
#print axioms Triple.reg
#print axioms Triple.base_mem
#print axioms Triple.rotate_base
#print axioms Triple.p_axis
#print axioms Triple.q_axis
#print axioms Triple.r_axis
#print axioms Triple.inP
#print axioms Triple.inQ
#print axioms Triple.inR
#print axioms Triple.disk
#print axioms Triple.long
end
end OrchardAudit86.Weave
