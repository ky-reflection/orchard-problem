import research.phase86.Partition
import research.phase86.AnchorActual
import research.phase86.Loss

/-!
# Subquadratic stability for real point sets

This proof uses the project's original definitions of defects, budget,
Parent and Conclusion. The auxiliary sets of ordered strips, axes, poles
and schedules are constructed inside the proof.
-/
namespace OrchardAudit86
open Finset Orchard Orchard.Dual Orchard.RealRows Orchard.RealRows.TheoremC
open GP.Arc Weave Filter Topology
open scoped Classical
noncomputable section

/-- Use a single coefficient for the two branches. -/
theorem branch_constants :
    ∃ C : ℕ, 6 * Anchor.price (10^26) ≤ C ∧ GP.gpConstant 6 GP.routeFactor ≤ C :=
  ⟨_,le_max_left _ _,le_max_right _ _⟩

theorem count_disjoint {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ} {k C : ℕ}
    (a : 6 * Anchor.price (10^26) ≤ C) (g : GP.gpConstant 6 GP.routeFactor ≤ C)
    (cut : Anchor.Cut S τ) (hs : Spans S) (sub : V ⊆ tripleLines S)
    (ord : Anchor.Ordered S V (k^3+2)) (hn : 4 ≤ S.card) (hk : 2 ≤ k)
    (hm : k^2 * maxLine S ≤ S.card) :
    (concurrentSet S τ V).card ≤ C*(S.card+defects S+(tripleLines S \ V).card) ∧
    k*(V \ concurrentSet S τ V).card ≤ 2*C*S.card^2 := by
  have h : 4 ≤ k^3+2 := by have := Nat.pow_le_pow_left hk 3;omega
  have ap := Anchor.ap_actual (concurrentSet S τ V) cut hs sub (four sub ord h)
    (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  constructor
  · apply ap.trans
    calc
      _ ≤ Anchor.price (10^26) * (6*(S.card+defects S+(tripleLines S \ V).card)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 6 * Anchor.price (10^26) * (S.card+defects S+(tripleLines S \ V).card) := by
        rw [← mul_assoc, Nat.mul_comm _ 6]
      _ ≤ _ := Nat.mul_le_mul_right _ a
  exact (remainder sub ord cut hs hk hn hm).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g))

/-- Uniform finite form. The defect cutoff is an absolute constant times n². -/
theorem stability :
    ∃ N K : ℕ, 0 < K ∧ ∀ S : Finset Point, N ≤ S.card →
      K * defects S ≤ S.card^2 → Conclusion S := by
  obtain ⟨C,a,g⟩ := branch_constants
  let k := 100*(C+1)
  have hk : 2 ≤ k := by unfold k; omega
  let h := k^3+2
  obtain ⟨u,N,K,N₀,K₀,select⟩ := select_thresholds h (2*k)
  refine ⟨N,K,by omega,?_⟩
  intro S hn hd
  by_contra fail
  obtain ⟨d,b⟩ := select S hn hd fail
  have power := Nat.pow_le_pow_left (show k ≤ 2*k by omega) 4
  have n : 1000000000+4*k^4 ≤ S.card := by omega
  have d' : (1000000000+4*k^4)*defects S ≤ S.card^2 := (Nat.mul_le_mul_right _ (by omega)).trans hd
  have t := large_triples S (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans d')
  have m := scale_line S k (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans d')
  have hs := spans_of_triple (by omega : 4 ≤ S.card) (by
    have e : 0 < S.card^2 := pow_pos (by omega) _
    omega)
  obtain ⟨τ,cut⟩ := Anchor.cut_exists S
  let V := centers S u h
  have sub := centers_sub S u h
  have ord := ordered hs u h (by unfold h; have := Nat.pow_le_pow_left hk 3;omega)
  obtain ⟨ap,gp⟩ := count_disjoint a g cut hs sub ord (by omega) hk m
  have e : triples S ≤ (concurrentSet S τ V).card + (V \ concurrentSet S τ V).card +
      (tripleLines S \ V).card := by
    rw [add_comm (concurrentSet S τ V).card,
      card_sdiff_add_card_eq_card (show concurrentSet S τ V ⊆ V from filter_subset _ _),
      add_comm,card_sdiff_add_card_eq_card sub]
    exact le_rfl
  exact squeeze S.card C k (defects S) _ _ _ _ _ (by omega) le_rfl
    (by rw [add_comm];exact (Nat.mul_le_mul_right _ (show k ≤ 2*k by omega)).trans d)
    t ap gp (by
      change k*((tripleLines S \ V).card+(tripleLines S \ V).card) ≤ S.card^2
      rw [← two_mul,← mul_assoc,Nat.mul_comm k 2]
      exact b) e

/-- Every sequence with size tending to infinity and defect o(n²)
eventually admits a parent within 1254 times the rounded defect budget. -/
theorem subquadratic {P : ℕ → Finset Point}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => (defects (P i) : ℝ) / ((P i).card : ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Conclusion (P i) := by
  obtain ⟨N,K,hK,f⟩ := stability
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  filter_upwards [hn.eventually (eventually_ge_atTop (N+1)),
    hd.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(K:ℝ)))] with i ni di
  have p : 0 < ((P i).card:ℝ) := by exact_mod_cast (show 0 < (P i).card by omega)
  have x := (div_lt_div_iff₀ (pow_pos p 2) kp).mp di
  rw [one_mul,mul_comm] at x
  exact f _ (by omega) (by exact_mod_cast x.le)

#print axioms count_disjoint
#print axioms stability
#print axioms subquadratic
end
end OrchardAudit86
