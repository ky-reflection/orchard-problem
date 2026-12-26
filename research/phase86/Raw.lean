import research.phase86.Stability
import research.translation.Phase7Semantics

/-!
# Consumer version of subquadratic stability
Only the normalized projective point set is claimed to be unique.
The proof uses the budget-only uniqueness result of Phase 7.
-/
namespace OrchardAudit86
open Finset Orchard Orchard.ProjectiveCubic Orchard.RealRows Orchard.RealRows.TheoremC
open Orchard.Homogeneous (lift)
open Filter Topology
open scoped Classical
noncomputable section

theorem canonical :
    ∃ N K : ℕ, 0 < K ∧ ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      K * D ≤ S.card^2 →
      ∃! H : Finset Homogeneous, RealParent H ∧
        (S.image lift \ H).card + (H \ S.image lift).card ≤
          1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ := by
  obtain ⟨N,K,_,good⟩ := stability
  refine ⟨N+1000000000,K+1000000000,by omega,?_⟩
  intro S hn
  dsimp only
  rw [(raw_defect S).2.1,real_ceiling (by omega : 0 < S.card)]
  intro hd
  have b := budget_ok S (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans hd)
  have c := good S (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans hd)
  have e := canonical_of_budget b c
  simpa only [NearParent,parent_iff_real,edits_eq] using e

theorem raw_subquadratic {P : ℕ → Finset (ℝ × ℝ)}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i =>
        (((P i).card.choose 2 - 3 * (linesOfSize (P i) 3).card : ℕ) : ℝ) /
          ((P i).card : ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let S := P i
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      ∃! H : Finset Homogeneous, RealParent H ∧
        (S.image lift \ H).card + (H \ S.image lift).card ≤
          1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ := by
  obtain ⟨N,K,hK,f⟩ := canonical
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  filter_upwards [hn.eventually (eventually_ge_atTop (N+1)),
    hd.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(K:ℝ)))] with i ni di
  have p : 0 < ((P i).card:ℝ) := by exact_mod_cast (show 0 < (P i).card by omega)
  have x := (div_lt_div_iff₀ (pow_pos p 2) kp).mp di
  rw [one_mul,mul_comm] at x
  exact f _ (by omega) (by exact_mod_cast x.le)

#print axioms canonical
#print axioms raw_subquadratic
end
end OrchardAudit86
