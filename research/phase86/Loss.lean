import research.phase86.GPClosure
import research.phase86.Bridge

/- Fix the desired radius and accuracy first. Only after choosing the
strip length are the defect and size thresholds chosen. -/
namespace OrchardAudit86
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC Orchard.ProjectiveCubic
open GP.Arc
open scoped Classical

theorem budget_product (S : Finset Point) (hn : 1 ≤ S.card) :
    S.card * budget S ≤ defects S + S.card := by
  unfold budget
  rcases le_total ((defects S + S.card - 1) / S.card) 1 with h|h
  · rw [max_eq_left h,mul_one]
    omega
  rw [max_eq_right h,Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (by omega)

theorem support_size (S : Finset Point) (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card^2) (fail : ¬Conclusion S) :
    ∀ X, Support S X → X.card ≤ 102*budget S := by
  obtain ⟨tr,co⟩ := trace_on_failure S hn hd fail
  rintro X (⟨C,rfl⟩|⟨Q,e,rfl⟩)
  · exact (tr C).le
  have := co Q e
  omega

theorem loss_arithmetic {n D B t u h z H k : ℕ}
    (u₀ : 0 < u) (length : 2*k*H*z ≤ u) (trace : n*t ≤ D+n)
    (small : (2*k*H*(90*(u+h+1)+102*z))*(D+n) ≤ n^2)
    (cost : u*B ≤ H*(90*u*(u+h+1)*D + z*(n*(102*t)*u+n^2))) :
    k*B ≤ n^2 := by
  have a : 2*k*H*(90*u*(u+h+1)*D + z*(n*(102*t)*u)) ≤ u*n^2 := by
    apply le_trans _ (Nat.mul_le_mul_left u small)
    nlinarith only [Nat.mul_le_mul_left (204*k*H*z*u) trace,
      Nat.zero_le (2*k*H*90*u*(u+h+1)*n)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*u by omega)
  nlinarith only [Nat.mul_le_mul_left (2*k) cost,a,Nat.mul_le_mul_right (n^2) length]

theorem select_thresholds (h k : ℕ) :
    ∃ u N K : ℕ, 1000000000+4*k^4 ≤ N ∧ 1000000000+4*k^4 ≤ K ∧
      ∀ S : Finset Point, N ≤ S.card → K*defects S ≤ S.card^2 → ¬ Conclusion S →
        k*(S.card + defects S) ≤ S.card^2 ∧
        k*(tripleLines S \ centers S u h).card ≤ S.card^2 := by
  let H := 1+4*(2*h+1)
  let u := 5000*seedM+2*k*H*bill+1
  let L := 2*k*H*(90*(u+h+1)+102*bill)
  let N := 1000000000+4*k^4+2*L+2*k
  have n₀ : 1000000000+4*k^4 ≤ N := by unfold N;omega
  have h₁ : 2*L ≤ N := by unfold N;omega
  have h₂ : 2*k ≤ N := by unfold N;omega
  refine ⟨u,N,N,n₀,n₀,?_⟩
  intro S hn hd fail
  have hns : 1000000000 ≤ S.card := by omega
  have hds : 1000000000 * defects S ≤ S.card^2 :=
    (Nat.mul_le_mul_right _ (by omega)).trans hd
  have both (j : ℕ) (hj : 2*j ≤ N) : j*(defects S + S.card) ≤ S.card^2 := by
    nlinarith only [Nat.mul_le_mul_right S.card (hj.trans hn),
      (Nat.mul_le_mul_right (defects S) hj).trans hd]
  have hu : 5000*seedM ≤ u := by unfold u; omega
  have c := actual_cost (budget_ok S hns hds) (support_size S hns hds fail) hu h
  exact ⟨by rw [add_comm];exact both k h₂,
    loss_arithmetic (by unfold u;omega : 0 < u)
      (by unfold u;omega : 2*k*H*bill ≤ u)
      (budget_product S (by omega)) (both L h₁) c⟩

#print axioms budget_product
#print axioms support_size
#print axioms loss_arithmetic
#print axioms select_thresholds
end OrchardAudit86
