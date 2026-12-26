import research.phase86.Projective

/- The two raw checks below deliberately expand the conclusions in
terms of the subgroup, the projective point set, and edits. -/
namespace Phase86Check
open Finset Filter Topology Orchard Orchard.ProjectiveCubic Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

def closedTranslate (H : Finset Homogeneous) : Prop :=
  ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
    (∃ o : Pt C, letI := asGroup o (medial C)
      ∃ (G : AddSubgroup (Pt C)) (_ : Fintype G) (a : Pt C),
        B = univ.image (fun p : G => (p : Pt C) + a)) ∧
    (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧ H = B.image Pt.rep

example : ∃ N K : ℕ, 0 < K ∧ ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    K * defects S ≤ S.card^2 → Conclusion S := OrchardAudit86.stability

example : ∀ (P : ℕ → Finset (ℝ × ℝ)),
    Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i =>
      (((P i).card.choose 2 - 3*(linesOfSize (P i) 3).card : ℕ) : ℝ) /
      ((P i).card : ℝ)^2) atTop (𝓝 0) →
    ∀ᶠ i in atTop, let S := P i
      let d := S.card.choose 2 - 3*(linesOfSize S 3).card
      ∃! H : Finset Homogeneous, closedTranslate H ∧
        (S.image Homogeneous.lift \ H).card + (H \ S.image Homogeneous.lift).card ≤
          1254 * max 1 ⌈(d : ℝ) / S.card⌉₊ := @OrchardAudit86.raw_subquadratic

def deficit (S : Finset Homogeneous) : ℕ :=
  S.card.choose 2 - 3 * ((S.offDiag.filter fun pq =>
    (S.filter fun r => Homogeneous.det pq.1 pq.2 r = 0).card = 3).card / 6)

example : ∀ (P : ℕ → Finset Homogeneous),
    (∀ i, ∀ p ∈ P i, p.z = 1 ∨ p.z = 0 ∧ (p.x = 1 ∨ p.x = 0 ∧ p.y = 1)) →
    Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i => (deficit (P i) : ℝ) / ((P i).card : ℝ)^2) atTop (𝓝 0) →
    ∀ᶠ i in atTop, ∃! H : Finset Homogeneous, closedTranslate H ∧
      (P i \ H).card + (H \ P i).card ≤
        1254 * max 1 ⌈(deficit (P i) : ℝ) / (P i).card⌉₊ :=
  @OrchardAudit86.projective_subquadratic

#print axioms OrchardAudit86.stability
#print axioms OrchardAudit86.subquadratic
#print axioms OrchardAudit86.canonical
#print axioms OrchardAudit86.raw_subquadratic
#print axioms OrchardAudit86.projective_stability
#print axioms OrchardAudit86.projective_subquadratic
end
end Phase86Check
