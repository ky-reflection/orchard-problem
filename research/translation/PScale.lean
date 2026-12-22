import research.translation.PResolve
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

/-! A finer version of the incidence scale window. We use the same q
for the local strip length, heavy threshold, and cross-pencil estimate. -/

theorem window {n t : ℕ} (hn : t^10000 ≤ n) (ht : 2^10000 ≤ t) :
    ∃ q : ℕ, t ≤ q ∧ q^10000 ≤ n ∧ n ≤ q^10001 := by
  let I := (range (n+1)).filter fun j => j^10000 ≤ n
  have lt : t ≤ n := (Nat.le_self_pow (by decide : 10000 ≠ 0) t).trans hn
  have he : t ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  let q := I.max' ⟨t,he⟩
  have hq : t ≤ q := le_max' _ _ he
  refine ⟨q,hq,(mem_filter.mp (max'_mem I ⟨t,he⟩)).2,?_⟩
  have hu : n < (q+1)^10000 := by
    by_contra! ha
    have l := (Nat.le_self_pow (by decide : 10000 ≠ 0) (q+1)).trans ha
    have hj : q+1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
    exact Nat.not_succ_le_self q (le_max' I _ hj)
  have qp := (show 0 < 2^10000 from pow_pos (by decide) _).trans_le (ht.trans hq)
  apply hu.le.trans
  apply (Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) _).trans
  rw [mul_pow,pow_succ' q 10000]
  exact Nat.mul_le_mul_right _ (ht.trans hq)

variable {b : ℕ}

theorem long_enough (h : 5 ≤ b) (lo : b^10000 ≤ S.card) (d) (hd : Long S d) :
    b^4997+3 ≤ d := by
  have e : b^4998 ≤ d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5000 ≠ 0)).mp
    apply le_trans _ ((Nat.pow_le_pow_left lo 2499).trans hd)
    rw [← pow_mul,← pow_mul]
  have u := Nat.one_le_pow 4997 _ (show 0 < b by omega)
  have w := Nat.mul_le_mul_right (b^4997) h
  rw [pow_succ' b 4997] at e
  omega

theorem d_bound (hp : 0 < b) (hi : S.card ≤ b^10001) (hr : InRange S) :
    defects S ≤ b^15003 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
  apply le_trans (hr.trans (Nat.pow_le_pow_left hi 15001))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem limits (h : 5 ≤ b) (lo : b^10000 ≤ S.card) (hi : S.card ≤ b^10001)
    (hd : defects S ≤ b^15003) : Limits S (b^4997) (b^5004) (b^9950) := by
  have hp : 0 < b := by omega
  refine ⟨pow_pos hp _,?_,?_,?_,?_,?_⟩
  · rw [← pow_add]; exact hi
  · have e : 4*b^4997+1 ≤ b^4998 := by
      have u := Nat.one_le_pow 4997 _ hp
      have w := Nat.mul_le_mul_right (b^4997) h
      rw [pow_succ' b 4997]
      omega
    apply (Nat.pow_le_pow_left e 5000).trans
    apply le_trans _ (Nat.pow_le_pow_left lo _)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi 9745)).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  · exact (show 4 ≤ b by omega).trans (Nat.le_self_pow (by decide) b)
  apply (Nat.mul_le_mul (show 4 ≤ b by omega) hd).trans
  rw [← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem expenses {M : Finset Homogeneous} {G : Homogeneous → Rechart}
    (h : 2000000000 ≤ b) (lo : b^10000 ≤ S.card) (hi : S.card ≤ b^10001)
    (hd : defects S ≤ b^15003) (no : ¬ BigGrid S)
    (v : ∀ O ∈ M, Normal O ∧ Pole S O (G O)) :
    2400000 * Grid.mass S S (charge S (b^4997) (b^9990) M G) ≤ S.card^2 := by
  have hp : 0 < b := by omega
  let H := heavy S (b^4997) (b^9990) M
  have r : (∑ O ∈ M, (reach S (b^4997) O).card) ≤ 16*b^10006 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 4997)
    apply (reach_bound _ _ _).trans
    rw [mul_left_comm (b^4997),← pow_add]
    exact Nat.mul_le_mul_left _ hd
  have a : H.card ≤ 16*b^16 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 9990)
    rw [mul_assoc,← pow_add]
    exact (heavy_bound S (b^4997) (b^9990) M).trans r
  have c := excluded_bound (G := G) (H := H) (limits (by omega) lo hi hd) no
    (fun O ho => v O (mem_filter.mp ho).1)
  have e : S.card * (excluded S (b^4997) G H).card ≤ 512*b^19996 := by
    apply (Nat.mul_le_mul hi (c.trans (Nat.mul_le_mul a
      (Nat.mul_le_mul_right _ a)))).trans
    rw [mul_mul_mul_comm 16 (b^16) 2,← pow_add,mul_mul_mul_comm,← pow_add,
      mul_left_comm,← pow_add]
    exact Nat.mul_le_mul_left 512 (Nat.pow_le_pow_right hp (by decide))
  have l : b^9990 * (∑ O ∈ M, (reach S (b^4997) O).card) ≤ 16*b^19996 := by
    apply (Nat.mul_le_mul_left _ r).trans
    rw [mul_left_comm,← pow_add]
  have u := (charge_bound S (b^4997) (b^9990) M G).trans (Nat.add_le_add l e)
  apply le_trans _ (Nat.pow_le_pow_left lo 2)
  rw [← pow_mul]
  have k : 2000000000*b^19996 ≤ b^(10000*2) := by
    apply (Nat.mul_le_mul_right _ h).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  omega

end Orchard.RealRows.TheoremC.Pencil
