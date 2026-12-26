import research.phase86.PoleStepTriples

/-! All corners of a nonconcurrent triple remain finite, and one cyclic
reading begins with a shortest physical axis. -/
open Finset Orchard
namespace OrchardAudit86.Weave
open GP
open scoped Classical
noncomputable section
variable {S : Finset Point} {n : ℕ} {τ ε : ℝ}

def meet (X Y : Point) : Point :=
  let a := (X.2-Y.2)/(X.1-Y.1)
  (a,X.2-a*X.1)

theorem meet_on {X Y : Point} (e : X.1 ≠ Y.1) :
    onAxis (meet X Y) X ∧ onAxis (meet X Y) Y := by
  have h := div_mul_cancel₀ (X.2-Y.2) (sub_ne_zero.mpr e)
  simp only [onAxis,meet]
  constructor
  · ring
  · linear_combination -h

theorem common_pole {X Y Z P : Point} (a : onAxis P X) (b : onAxis P Y) (c : onAxis P Z) :
    Collinear X Y Z := by
  unfold onAxis at *
  unfold Collinear
  rw [← a,← b,← c]
  ring

theorem rotate_collinear (X Y Z : Point) : Collinear Y Z X ↔ Collinear X Y Z := by
  unfold Collinear
  constructor <;> intro h <;> linear_combination h

namespace Triple
variable (G : Triple S n)
def GPCase (τ : ℝ) :=
  ¬Collinear (address τ G.axisP) (address τ G.axisQ) (address τ G.axisR)

def Smallest :=
  (pointsOn S G.axisP).card ≤ (pointsOn S G.axisQ).card ∧
  (pointsOn S G.axisP).card ≤ (pointsOn S G.axisR).card

theorem rotate_gp (gp : G.GPCase τ) : G.rotate.GPCase τ :=
  fun h => gp ((rotate_collinear _ _ _).mp h)

theorem first_short (gp : G.GPCase τ) :
    ∃ W : Triple S n, W.base = G.base ∧ W.GPCase τ ∧ W.Smallest := by
  by_cases h : G.Smallest
  · exact ⟨G,rfl,gp,h⟩
  let a := (pointsOn S G.axisP).card
  let b := (pointsOn S G.axisQ).card
  let c := (pointsOn S G.axisR).card
  change ¬(a ≤ b ∧ a ≤ c) at h
  rcases le_total b c with e|e
  · refine ⟨G.rotate,G.rotate_base,G.rotate_gp gp,?_⟩
    change b ≤ c ∧ b ≤ a
    omega
  · refine ⟨G.rotate.rotate,G.rotate.rotate_base.trans G.rotate_base,
      G.rotate.rotate_gp (G.rotate_gp gp),?_⟩
    change c ≤ a ∧ c ≤ b
    omega

def corner (τ ε : ℝ) := meet (Tilted.loc τ ε G.axisP) (Tilted.loc τ ε G.axisQ)

theorem corner_hits (H : Tilted S τ ε) :
    onAxis (G.corner τ ε) (G.ticket τ ε).2 ∧
    onAxis (G.corner τ ε) (G.rotate.ticket τ ε).2 :=
  meet_on (fun e => G.axes.distinct.1 (H.distinct G.p_axis G.q_axis e))

theorem next_ne (H : Tilted S τ ε) (gp : G.GPCase τ) :
    G.corner τ ε ≠ G.rotate.corner τ ε := by
  intro e
  have hx := G.corner_hits H
  have hz := (G.rotate.corner_hits H).2
  rw [← e] at hz
  exact gp ((tilt_collinear ε _ _ _).mp (common_pole hx.1 hx.2 hz))

theorem corner_distinct (H : Tilted S τ ε) (gp : G.GPCase τ) :
    G.corner τ ε ≠ G.rotate.rotate.corner τ ε ∧
    G.rotate.rotate.corner τ ε ≠ G.rotate.corner τ ε ∧
    G.rotate.corner τ ε ≠ G.corner τ ε :=
  ⟨(G.rotate.rotate.next_ne H (G.rotate.rotate_gp (G.rotate_gp gp))).symm,
   (G.rotate.next_ne H (G.rotate_gp gp)).symm,(G.next_ne H gp).symm⟩

theorem size (H : Tilted S τ ε) :
    axisSize H.sweep id (G.ticket τ ε) = ((pointsOn S G.axisP).card:ℝ) :=
  congrArg (fun I : Finset Point => (I.card:ℝ)) (H.hits G.p_axis)

end Triple
#print axioms meet_on
#print axioms common_pole
#print axioms rotate_collinear
#print axioms Triple.rotate_gp
#print axioms Triple.first_short
#print axioms Triple.corner_hits
#print axioms Triple.next_ne
#print axioms Triple.corner_distinct
#print axioms Triple.size
end
end OrchardAudit86.Weave
