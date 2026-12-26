import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Integer indices of occupied half-open dyadic cells at a finite bottom level.
   The floor convention for negative indices is part of the theorem. -/
namespace OrchardAudit86
open Finset

def up (x : ℤ) := x / 2
def forks (U : Finset ℤ) : Finset ℤ :=
  (U.image up).filter fun v => 2*v ∈ U ∧ 2*v+1 ∈ U

theorem fork_monotone {U V : Finset ℤ} (h : U ⊆ V) :
    forks U ⊆ forks V := by
  intro v hv
  obtain ⟨hm,hl,hr⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨image_mono up h hm,h hl,h hr⟩

theorem fork_step (U : Finset ℤ) :
    (U.image up).card + (forks U).card = U.card := by
  have f (v : ℤ) (hv : v ∈ U.image up) :
      (∑ _x ∈ U.filter (fun x => up x = v), (1 : ℕ)) =
        1 + (if 2*v ∈ U ∧ 2*v+1 ∈ U then 1 else 0) := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp hv
    have aux (y : ℤ) : up y = v ↔ y = 2*v ∨ y = 2*v+1 := by unfold up; omega
    have ha := (aux x).mp ex
    have hne : 2*v ≠ 2*v+1 := by omega
    by_cases l : 2*v ∈ U
    · by_cases r : 2*v+1 ∈ U
      · have e : U.filter (fun t => up t = v) = {2*v,2*v+1} := by
          ext y
          simp only [mem_filter,aux,mem_insert,mem_singleton]
          exact ⟨fun h => h.2,fun h => ⟨by rcases h with rfl|rfl <;> assumption,h⟩⟩
        simp [e,l,r,hne]
      · have e : U.filter (fun t => up t = v) = {2*v} := by
          ext y
          simp only [mem_filter,aux,mem_singleton]
          grind
        simp [e,r]
    · have r : 2*v+1 ∈ U := by grind
      have e : U.filter (fun t => up t = v) = {2*v+1} := by
        ext y
        simp only [mem_filter,aux,mem_singleton]
        grind
      simp [e,l]
  have h := sum_fiberwise_of_maps_to (s := U) (t := U.image up) (g := up)
    (fun i hi => mem_image_of_mem up hi) (fun _ => (1 : ℕ))
  rw [sum_congr rfl f, sum_add_distrib, ← sum_filter] at h
  simpa [forks] using h

def occupied (U : Finset ℤ) : ℕ → Finset ℤ
  | 0 => U
  | i+1 => (occupied U i).image up

theorem fork_exact (U : Finset ℤ) (N : ℕ) :
    (occupied U N).card + ∑ i ∈ range N, (forks (occupied U i)).card = U.card := by
  induction N with
  | zero => simp [occupied]
  | succ n ih =>
    rw [sum_range_succ,occupied]
    have h := fork_step (occupied U n)
    omega

theorem window_budget (U : Finset ℤ) (N K : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range K, (forks (occupied U (i+j))).card) ≤ K*U.card := by
  rw [sum_comm]
  have h (j : ℕ) (_ : j ∈ range K) :
      (∑ i ∈ range N, (forks (occupied U (i+j))).card) ≤ U.card := by
    let a := fun i => (forks (occupied U i)).card
    have p := fork_exact U (j+N)
    have e := Finset.sum_range_add a j N
    simp only [a] at e
    simp_rw [Nat.add_comm j] at e
    rw [Nat.add_comm j] at p
    omega
  simpa using (sum_le_sum h)

variable {ι : Type*}

/-- Ordered weighted triangles, without diagonal or symmetry restrictions. -/
theorem triangle_sq (s : Finset ι) (u : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, u i j * (∑ k ∈ s, u j k * u k i)) ^ 2 ≤
    (∑ i ∈ s, ∑ j ∈ s, u i j ^ 2) ^ 3 := by
  let a (i : ι) := ∑ j ∈ s, u i j ^ 2
  let b (j : ι) := ∑ i ∈ s, u i j ^ 2
  have h := sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun p => u p.1 p.2)
    (fun p => ∑ k ∈ s, u p.2 k * u k p.1)
  simp only [sum_product] at h
  have h2 : (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ s, u j k * u k i)^2) ≤
      (∑ i ∈ s, ∑ j ∈ s, u i j ^ 2)^2 := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, a j * b i := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        exact sum_mul_sq_le_sq_mul_sq s (u j) (fun k => u k i)
      _ = (∑ j ∈ s, a j) * ∑ i ∈ s, b i := by simp only [← sum_mul,← mul_sum]
      _ = _ := by
        have hab : (∑ i ∈ s, b i) = ∑ j ∈ s, a j := by unfold b a; rw [sum_comm]
        rw [hab,sq]
  exact h.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

theorem small_edge (a b c L : ℕ) (ha : a ≤ L) (hbc : b ≤ c) :
    (a*b)^2 ≤ L*(a*b*c) := by
  calc
    _ = (a*b)*(a*b) := sq _
    _ ≤ (L*c)*(a*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hbc)
    _ = _ := by ring

theorem edit_bound (n m e r D : ℕ) (hm : n=m+e)
    (out inside : ℕ) (disjoint : inside + out ≤ D)
    (external : e*(m+1) ≤ out + e*(e+2*r+12))
    (internal : r*m ≤ 2*inside + r*(r+6+2*e)) :
    (r+2*e)*n ≤ 2*D + (r+2*e)*(3*e+2*r+12) := by
  subst n
  nlinarith only [external,internal,disjoint,Nat.zero_le (2*e^2+r^2+2*e+6*r)]

#print axioms fork_monotone
#print axioms fork_step
#print axioms fork_exact
#print axioms window_budget
#print axioms triangle_sq
#print axioms small_edge
#print axioms edit_bound

theorem up_after (U : Finset ℤ) (i j : ℕ) :
    occupied (occupied U i) j = occupied U (i+j) := by
  induction j with
  | zero => rfl
  | succ j hj => exact congrArg (Finset.image up) hj

theorem up_mono {U V : Finset ℤ} (h : U ⊆ V) (i : ℕ) :
    occupied U i ⊆ occupied V i := by
  induction i with
  | zero => exact h
  | succ i hi => exact image_mono up hi

/-- At a fixed scale a representative interval contributes occupied cells V x.
    The geometric inputs are separation at the initial scale, concentration at
    depth K, and disjointness of the representative fork sets. -/
theorem representative_forks (U : Finset ℤ) (i K : ℕ) (t : Finset ι) (V : ι → Finset ℤ)
    (sub : ∀ x ∈ t, V x ⊆ occupied U i)
    (small : ∀ x ∈ t, 2*(occupied (V x) K).card ≤ (V x).card)
    (sep : ∀ j ∈ range K, (t : Set ι).PairwiseDisjoint
      (fun x => forks (occupied (V x) j))) :
    (∑ x ∈ t, (V x).card) ≤
       2 * ∑ j ∈ range K, (forks (occupied U (i+j))).card := by
  calc
    _ ≤ ∑ x ∈ t, 2 * ∑ j ∈ range K, (forks (occupied (V x) j)).card := by
      apply sum_le_sum
      intro x hx
      have h := fork_exact (V x) K
      have h' := small x hx
      omega
    _ = 2 * ∑ j ∈ range K, ∑ x ∈ t, (forks (occupied (V x) j)).card := by
      rw [← mul_sum,sum_comm]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro j hj
      rw [← card_biUnion (sep j hj)]
      apply card_le_card
      intro y hy
      obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
      rw [← up_after]
      exact fork_monotone (up_mono (sub x hx) j) hxy

/-- No factor depending on N is lost, even if centers at different scales
    were exposed by different groups. -/
theorem ap_ledger (U : Finset ℤ) (N K C : ℕ) (T : ℕ → Finset ι)
    (V : ℕ → ι → Finset ℤ) (load : ℕ → ℕ)
    (charge : ∀ i ∈ range N, load i ≤ C * ∑ x ∈ T i, (V i x).card)
    (sub : ∀ i ∈ range N, ∀ x ∈ T i, V i x ⊆ occupied U i)
    (small : ∀ i ∈ range N, ∀ x ∈ T i, 2*(occupied (V i x) K).card ≤ (V i x).card)
    (sep : ∀ i ∈ range N, ∀ j ∈ range K, (T i : Set ι).PairwiseDisjoint
      (fun x => forks (occupied (V i x) j))) :
    (∑ i ∈ range N, load i) ≤ 2*C*K*U.card := by
  calc
    _ ≤ ∑ i ∈ range N, C*(2 * ∑ j ∈ range K, (forks (occupied U (i+j))).card) := by
      apply sum_le_sum
      intro i hi
      exact (charge i hi).trans (Nat.mul_le_mul_left C
        (representative_forks U i K (T i) (V i) (sub i hi) (small i hi) (sep i hi)))
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_left 2
        (window_budget U N K))).trans_eq (by ring)

/-- Entrywise triangle capacities give the local GP estimate.
    Each unordered triangle has six ordered copies when used with a symmetric table. -/
theorem gp_ledger (s : Finset ι) (u : ι → ι → ℝ) (A : ι → ι → ι → ℝ)
    (L W : ℝ) (hw : ∑ i ∈ s, ∑ j ∈ s, u i j ^ 2 ≤ W)
    (nonneg : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, 0 ≤ A i j k)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
        A i j k ≤ L * (u i j * (u j k * u k i))) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k)^2 ≤ L^2*W^3 := by
  have hc : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k) ≤
      L * ∑ i ∈ s, ∑ j ∈ s, u i j * (∑ k ∈ s, u j k * u k i) := by
    simp only [mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum (cap i hi j hj)
  have h₀ : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg (nonneg i hi j hj)
  have p := pow_le_pow_left₀ h₀ hc 2
  rw [mul_pow] at p
  exact p.trans (mul_le_mul_of_nonneg_left
    ((triangle_sq s u).trans (pow_le_pow_left₀ (by positivity) hw 3)) (sq_nonneg _))

#print axioms up_after
#print axioms up_mono
#print axioms representative_forks
#print axioms ap_ledger
#print axioms gp_ledger

end OrchardAudit86
