import research.phase86.GP
import research.phase86.LinearSweep

/-! The physical GP inputs use an affine chart in both planes. A primal
    point (m,b) belongs to the primal axis dual to (t,z) iff m*t+b=z.
    The chart must keep the finitely many relevant poles finite. -/
namespace OrchardAudit86.GP
open Finset Orchard
open scoped Classical
noncomputable section
variable {A : Type} {C P T : Type*}

def Uses (g : PoleTable C P T) (x : C) (u : T) : Prop :=
  u = (g.a x).1 ∨ u = (g.b x).1 ∨ u = (g.c x).1

def onAxis (p axis : Point) : Prop := p.1*axis.1 + p.2 = axis.2

def axisSize (s : Sweep.Lines A) (code : T → A × Point) (u : T) : ℝ :=
  (s.hits (code u).2.1 (code u).2.2).card

def shortest (s : Sweep.Lines A) (g : PoleTable C P T) (code : T → A × Point)
    (x : C) : ℝ := axisSize s code (g.a x).1

structure Physical (s : Sweep.Lines A) (S : Finset C) (g : PoleTable C P T)
    (center : C → Point) (code : T → A × Point) (pole : P → Point) : Prop where
  center_inj : Set.InjOn center ↑S
  hits : ∀ x ∈ S, (s.hits (center x).1 (center x).2).card = 3
  on_center : ∀ x ∈ S, ∀ u, Uses g x u → (code u).1 ∈ s.hits (center x).1 (center x).2
  unique_label : ∀ x ∈ S, ∀ u v, Uses g x u → Uses g x v → (code u).1 = (code v).1 → u = v
  code_inj : Set.InjOn code ↑g.tickets
  on_ticket : ∀ u ∈ g.tickets, (code u).1 ∈ s.hits (code u).2.1 (code u).2.2
  present : ∀ x ∈ S, ∀ u, Uses g x u → u ∈ g.tickets
  smallest : ∀ x ∈ S, ∀ u, Uses g x u → shortest s g code x ≤ axisSize s code u
  distinct : ∀ x ∈ S, (code (g.a x).1).1 ≠ (code (g.b x).1).1 ∧
      (code (g.a x).1).1 ≠ (code (g.c x).1).1
  endpoints : ∀ u ∈ g.oriented, g.edge u ∈ g.poles ×ˢ g.poles
  polar : ∀ u ∈ g.oriented, pole (g.edge u).1 ≠ pole (g.edge u).2 ∧
      onAxis (pole (g.edge u).1) (code u.1).2 ∧ onAxis (pole (g.edge u).2) (code u.1).2
  flip : ∀ u ∈ g.tickets, g.edge (u,true) = (g.edge (u,false)).swap
  triangle : ∀ x ∈ S,
      g.edge (g.a x) = ((g.tri x).1, (g.tri x).2.1) ∧
      g.edge (g.b x) = ((g.tri x).2.1, (g.tri x).2.2) ∧
      g.edge (g.c x) = ((g.tri x).2.2, (g.tri x).1)
end
end OrchardAudit86.GP
