import research.phase86.HoleFaces
/-! Phase 8.6, §3.1. The reflection theorem for arbitrary finite sparse
holes in a genuine integer hexagon. No incidence or orientation hypotheses. -/
open Finset
namespace OrchardAudit86.Hole

theorem inner_budget (t m e : ℕ) (ht : 0 < t)
    (hm : m*t ≤ 6*e) (hs : 144*e ≤ t*t) :
    4*(m*m) ≤ e := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht ht)
  calc
    4*(m*m)*(t*t) = 4*((m*t)*(m*t)) := by ring
    _ ≤ 4*((6*e)*(6*e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)
    _ = e*(144*e) := by ring
    _ ≤ e*(t*t) := Nat.mul_le_mul_left _ hs

theorem outer_budget (t n m e : ℕ)
    (hm : m*n ≤ 6*e) (hn : 2304*t ≤ n) :
    4*(m*(12*(8*t))) ≤ e := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
  calc
    _ = m*(2304*t) := by ring
    _ ≤ m*n := Nat.mul_le_mul_left _ hn
    _ ≤ _ := hm

theorem sparse_scale (R e : ℕ) (hr : 10^7 ≤ R) (hs : 10^20 * e ≤ 2*R^2) :
    144*e ≤ (R / 10^7) * (R / 10^7) := by
  let t := R / 10^7
  have h : R ≤ 20000000*t := by dsimp [t]; norm_num at *; omega
  have h' : 2*R^2 ≤ 800000000000000*(t*t) := by
    calc
      _ = 2*(R*R) := by ring
      _ ≤ 2*((20000000*t)*(20000000*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
      _ = _ := by ring
  change 144*e ≤ t*t
  norm_num at hs
  omega

/-- At least half of any sparse set of holes have a common cyclic
coordinate order for all of their at least floor(R/10000000) distinct
nonzero reflection trials. The order need only be common within one hole. -/
theorem reflection (R : ℕ) (E : Finset Pt)
    (hr : 10^7 ≤ R) (hs : 10^20 * E.card ≤ 2*R^2)
    (hbox : ∀ p ∈ E, inBox R p) :
    ∃ S : Finset Pt, S ⊆ E ∧ E.card ≤ 2*S.card ∧
      ∀ p ∈ S, Good R (R / 10^7) E p := by
  classical
  let t := R / 10^7
  let n := R / 12
  have ht : 0 < t := by dsimp [t]; norm_num at hr ⊢; omega
  have hn : 2304*t ≤ n := by dsimp [n,t]; omega
  have hn' : 12*n ≤ R := Nat.mul_div_le _ _
  let B := E.filter (fun p => ¬ Good R t E p)
  let I := B.filter (Interior R (8*t))
  let O := B.filter (fun p => ¬Interior R (8*t) p)
  have hi : I.card ≤ (heavy E t).card * (heavy E t).card := by
    apply cross_count
    intro p hp
    obtain ⟨hB, hin⟩ := mem_filter.mp hp
    obtain ⟨he, hb⟩ := mem_filter.mp hB
    exact inner_bad he hin hb
  have ho : O.card ≤ (heavy E n).card * (fringe R (8*t)).card := by
    apply cross_count
    intro p hp
    obtain ⟨hB, hout⟩ := mem_filter.mp hp
    obtain ⟨he, hb⟩ := mem_filter.mp hB
    exact outer_bad he (hbox p he) (by omega) hn' hout hb
  have hI : 4*I.card ≤ E.card :=
    (Nat.mul_le_mul_left 4 hi).trans (inner_budget t _ _ ht (heavy_count E t)
      (sparse_scale R _ hr hs))
  have hO : 4*O.card ≤ E.card :=
    (Nat.mul_le_mul_left 4 (ho.trans (Nat.mul_le_mul_left _ (fringe_count _ _)))).trans
      (outer_budget t n _ _ (heavy_count E n) hn)
  have hiO : I.card + O.card = B.card :=
    card_filter_add_card_filter_not (Interior R (8*t))
  let S := E.filter (Good R t E)
  have hsB : S.card + B.card = E.card := card_filter_add_card_filter_not (Good R t E)
  exact ⟨S, filter_subset _ _, by omega, fun _ hp => (mem_filter.mp hp).2⟩

#print axioms inner_budget
#print axioms outer_budget
#print axioms sparse_scale
#print axioms reflection
end OrchardAudit86.Hole
