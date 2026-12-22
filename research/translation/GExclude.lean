import research.translation.GTotal
import research.translation.CConic

/-! An actual proof of GridGoal. All exponents are compared after
clearing denominators; no asymptotic inequality is an input. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

variable {q K M : ℕ} {S U : Finset Point}

theorem parameters (hq : 257259456 ≤ q) (hk : K ≤ q^502) (kp : 0 < K) :
    Params K (q^100) (q^94) (q^910) (q^402) := by
  have qp : 0 < q := by omega
  refine ⟨kp,pow_pos qp _,pow_pos qp _,?_,?_,?_⟩
  · rw [← pow_add]
    exact hk
  · exact (Nat.mul_le_mul hk hk).trans (by rw [← pow_add,← pow_add])
  · apply (Nat.mul_le_mul hq (Nat.pow_le_pow_left hk 2)).trans
    rw [← pow_mul,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right qp (by decide)

theorem scales (hq : 0 < q) (lo : q^1000 ≤ S.card) (hi : S.card ≤ q^1001)
    (hr : InRange S) (hk : K^5000 ≤ S.card^2502) (hm : S.card^9745 ≤ M^10000) :
    K ≤ q^502 ∧ q^974 ≤ M ∧ defects S ≤ q^1502 := by
  refine ⟨?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 5000 ≠ 0)).mp
    apply (hk.trans (Nat.pow_le_pow_left hi _)).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)
  · apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    apply le_trans _ ((Nat.pow_le_pow_left lo _).trans hm)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)
  · apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    apply le_trans (hr.trans (Nat.pow_le_pow_left hi 15001))
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)

theorem cheapest {c : ArrangementRuns S} (h : Input S c) (hs : U ⊆ S)
    (hq : 0 < q) (hu : q^974 ≤ U.card) (hd : defects S ≤ q^1502) :
    ∃ p ∈ U, cost c p ≤ 90*q^528 := by
  have hp : 0 < q^974 := pow_pos hq _
  obtain ⟨p,hp',min⟩ := exists_min_image U (cost c) (card_pos.mp (hp.trans_le hu))
  have total : ∑ p ∈ U, cost c p ≤ 90*defects S := by
    have he := (c.system.subset_charge hs).trans h.charge
    have a : (↑(∑ p ∈ U, cost c p) : ℤ) = ∑ p ∈ U, (c.system.pivot p).charge := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (c.system.charge_nonneg i)
    apply Int.ofNat_le.mp
    rw [a]
    exact_mod_cast he
  have bound := (sum_le_sum min).trans (total.trans (Nat.mul_le_mul_left _ hd))
  rw [sum_const,smul_eq_mul] at bound
  refine ⟨p,hp',Nat.le_of_mul_le_mul_left ?_ hp⟩
  apply ((Nat.mul_le_mul_right _ hu).trans bound).trans
  rw [mul_left_comm (q^974),← pow_add]

private theorem triple (q k : ℕ) (hp : 0 < q) : 2*q^k + 1 ≤ 3*q^k := by
  have h : 1 ≤ q^k := Nat.one_le_pow _ _ hp
  omega

theorem insufficient {C : ℕ} (hq : 257259456 ≤ q) (hk : K ≤ q^502)
    (hc : C ≤ 90*q^528) :
    2*allowance K (q^100) (q^94) (q^910) (q^402) C + 1 < q^974 := by
  have qp : 0 < q := by omega
  have h1 : (12*q^402+6)*C ≤ 1620*q^930 := by
    have h : 1 ≤ q^402 := Nat.one_le_pow _ _ qp
    apply (Nat.mul_le_mul (show 12*q^402+6 ≤ 18*q^402 by omega) hc).trans
    rw [mul_mul_mul_comm,← pow_add]
    exact le_rfl
  have h2 : (2*q^910+1)*3 ≤ 9*q^930 := by
    apply (Nat.mul_le_mul_right 3 (triple q 910 qp)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right qp (by decide))
  have h3 : (2*q^100+1)*((2*q^100+1)*(2*q^94+1))*K ≤ 27*q^930 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (triple q 100 qp)
      (Nat.mul_le_mul (triple q 100 qp) (triple q 94 qp))) hk).trans
    rw [mul_mul_mul_comm 3 (q^100) 3 (q^94),← pow_add,
      mul_mul_mul_comm,← pow_add,mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right qp (by decide))
  have ht : 3313*q^930 < q^974 := by
    apply (Nat.mul_lt_mul_of_pos_right (show 3313 < q by omega) (pow_pos qp 930)).trans_le
    rw [← pow_succ']
    exact Nat.pow_le_pow_right qp (by decide)
  have h : 1 ≤ q^930 := Nat.one_le_pow _ _ qp
  unfold allowance
  omega

end FrameGrid
open FrameGrid

theorem grid_goal : GridGoal := by
  let t := max (2^1000) 257259456
  refine ⟨t^1000,?_⟩
  intro S c hn hr h _
  rintro ⟨K,M,hk,hm,a,b,d,U,hdet,hs,hu,grid⟩
  let g : Rechart := ⟨a,b,d,hdet⟩
  have ok (x) (hx : x ∈ U) : g.good x := (grid x hx).1
  have box (x) (hx : x ∈ U) : Box K (g.image x) := by
    obtain ⟨e,i,j,hi,hj,h1,h2⟩ := grid x hx
    exact ⟨i,j,hi,hj,(div_eq_iff e).mpr h1,(div_eq_iff e).mpr h2⟩
  obtain ⟨q,hq,lo,hi⟩ := scale_window hn (le_max_left _ _)
  have big : 257259456 ≤ q := (le_max_right _ _).trans hq
  have qp : 0 < q := by omega
  obtain ⟨ka,ma,da⟩ := scales qp lo hi hr hk hm
  obtain ⟨p,hp,hcost⟩ := cheapest h hs qp (ma.trans hu) da
  obtain ⟨i,_,hi,_,_⟩ := box p hp
  have bound := total_bound h hs hp ok box (parameters big ka (Nat.zero_lt_of_lt hi))
  exact (insufficient big ka hcost).not_ge ((ma.trans hu).trans bound)

/-- The sole remaining input is the original pencil goal. -/
theorem conditional_one (pencils : PencilGoal) : Statement :=
  conditional_two pencils grid_goal

#print axioms FrameGrid.scales
#print axioms FrameGrid.insufficient
#print axioms grid_goal
#print axioms conditional_one
end Orchard.RealRows.TheoremC
