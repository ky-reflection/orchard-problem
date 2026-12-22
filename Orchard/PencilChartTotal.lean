import Orchard.PencilPacking
import Orchard.PencilTotal

/-!
# Counting all marked directions in a cut chart

The open gaps give the list of positive jumps. The number of
marks minus the number of gaps is at most three, and each such
interval retains one site in the finite grid budget.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)} {T : Finset ℝ}

theorem chart_total (hc : GridClosed P) (hm : ∀ t ∈ T, p.Marked P t)
    (hcut : GoodCut p.profile.discr) (t : ℤ) :
    GridTotal P.card 1 t T.card := by
  let M := pencilGaps p.profile.discr T
  have hgap (e : ℝ × ℝ) : ∃ j : Bool → ℕ, e ∈ M →
      (∀ b, 0 < j b) ∧ Nonempty (p.profile.Gap (j false) (j true) e.1 e.2) ∧
        2*(j false+j true) ≤ (p.band P (Set.Ioo e.1 e.2)).card + 3 := by
    by_cases he : e ∈ M
    · obtain ⟨hl,hi⟩ := mem_pencilGaps.mp he
      obtain ⟨ha,hb,hab,_⟩ := mem_pencilLinks.mp hl
      have hj : p.Joined P e.1 e.2 := ⟨hab,hm _ ha,hm _ hb,hi⟩
      obtain ⟨i,j,hi,hj,hg,hh⟩ := hj.counted hc
      refine ⟨fun b => if b then j else i,fun _ => ⟨?_,hg,hh⟩⟩
      intro b
      cases b
      · exact hi
      exact hj
    exact ⟨fun _ => 0,fun h => (he h).elim⟩
  choose j hj using hgap
  have hs : M ⊆ pencilLinks T := pencilGaps.subset _ _
  let G : PencilGaps p.profile M j :=
    ⟨Prod.fst,Prod.snd,fun e he => (hj e he).1,
      fun _ he _ hf hn => pencilLinks.disjoint (hs he) (hs hf) hn,
      fun e he => Classical.choice (hj e he).2.1⟩
  have h₁ : M.card ≤ T.card ∧ T.card ≤ M.card + 3 :=
    pencilGaps.interval_count (fun u hu => (hm u hu).regular hc) p.profile.discr_degree hcut
  apply G.total (r := T.card-M.card) t (by omega) (by omega)
  have h₂ := bands_sum p P hs
  have h₃ : T.card + 2*M.card ≤ ∑ u ∈ T, (p.band P {u}).card := marked_sum hc hm
  have h₄ := Finset.sum_le_sum (s := M) (fun e he => (hj e he).2.2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h₄
  omega

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.chart_total
