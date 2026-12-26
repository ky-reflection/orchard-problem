import research.phase86.GPScale

/-! The shortest physical axis determines all layer membership. Dyadic growth
    of t corresponds to an eightfold increase of the shortest-axis length.
    Only nonempty layers require schedules. -/
namespace OrchardAudit86.GP
open Finset
noncomputable section
variable {C P T : Type*}

def scale (h : ℝ) (j : ℕ) : ℝ := h ^ ((1:ℝ)/3) * 2^j

def thin (S : Finset C) (d : C → ℝ) (n h : ℝ) (j : ℕ) :=
  S.filter (fun x => d x ^ 2 < n ∧ (scale h j)^3 ≤ d x ∧ d x < 8*(scale h j)^3)

def thick (S : Finset C) (d : C → ℝ) (n : ℝ) :=
  S.filter (fun x => n ≤ d x ^ 2)

theorem scale_ge_one {h : ℝ} (hh : 1 ≤ h) (j : ℕ) : 1 ≤ scale h j := by
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hh (by norm_num))
    (one_le_pow₀ (by norm_num))

theorem first_scale {h : ℝ} (hh : 1 ≤ h) : (scale h 0)^3 = h := by
  simp only [scale,pow_zero,mul_one]
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hh)]
  norm_num

theorem next_scale (h : ℝ) (j : ℕ) : (scale h (j+1))^3 = 8*(scale h j)^3 := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_cover {h d : ℝ} (hh : 1 ≤ h) (hd : h ≤ d) (N : ℕ)
    (hn : d < (scale h N)^3) :
    ∃ j ∈ range N, (scale h j)^3 ≤ d ∧ d < 8*(scale h j)^3 := by
  induction N with
  | zero => rw [first_scale hh] at hn; exact False.elim ((not_lt_of_ge hd) hn)
  | succ N ih =>
    by_cases he : d < (scale h N)^3
    · obtain ⟨j,hj,h₁,h₂⟩ := ih he
      exact ⟨j,mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _)),h₁,h₂⟩
    · rw [next_scale] at hn
      exact ⟨N,mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt he,hn⟩

theorem sum_layers (S : Finset C) (d : C → ℝ) {n h : ℝ} (hh : 1 ≤ h)
    (hd : ∀ x ∈ S, h ≤ d x) :
    ∃ N : ℕ, (S.card : ℝ) ≤ ((thick S d n).card : ℝ) +
      ∑ j ∈ range N, ((thin S d n h j).card : ℝ) := by
  classical
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt n (by norm_num : (1:ℝ) < 2)
  have hp : n < ((scale h N)^3)^2 := by
    calc
      _ < (2:ℝ)^N := hN
      _ ≤ scale h N := le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hh (by norm_num))
      _ ≤ ((scale h N)^3)^2 := by
        rw [← pow_mul]
        exact le_self_pow₀ (scale_ge_one hh N) (by decide)
  have sub : S ⊆ thick S d n ∪ (range N).biUnion (thin S d n h) := by
    intro x hx
    apply mem_union.mpr
    rcases le_or_gt n (d x ^ 2) with h₁|h₁
    · exact .inl (mem_filter.mpr ⟨hx,h₁⟩)
    right
    have hd' : 1 ≤ d x := hh.trans (hd x hx)
    have ht' : 1 ≤ (scale h N)^3 := one_le_pow₀ (scale_ge_one hh N)
    have h₂ : d x < (scale h N)^3 := (sq_lt_sq₀ (by linarith) (by linarith)).mp (h₁.trans hp)
    obtain ⟨j,hj,h₃⟩ := scale_cover hh (hd x hx) N h₂
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,h₁,h₃⟩⟩
  refine ⟨N,?_⟩
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast hcard

theorem octaves (N : ℕ) : (∑ j ∈ range N, ((1:ℝ)/2)^j) ≤ 2 := by
  have h := geom_sum_mul ((1:ℝ)/2) N
  have hn : 0 ≤ ((1:ℝ)/2)^N := by positivity
  linarith

theorem octave_bound {v : ℕ → ℝ} {h A : ℝ} (hh : 1 ≤ h) (ha : 0 ≤ A)
    (hv : ∀ j, v j * scale h j ≤ A) (N : ℕ) :
    (∑ j ∈ range N, v j) ≤ 2*A / h^((1:ℝ)/3) := by
  have h₀ : 0 < h := by linarith
  have hr := Real.rpow_pos_of_pos h₀ ((1:ℝ)/3)
  have aux (j : ℕ) (_ : j ∈ range N) : v j * h^((1:ℝ)/3) ≤ A*((1:ℝ)/2)^j := by
    have h := hv j
    unfold scale at h
    rw [one_div (2:ℝ),inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_assoc _ _ _).le.trans h)
  rw [le_div_iff₀ hr,sum_mul]
  apply le_trans (sum_le_sum aux)
  rw [← mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (octaves N) ha

variable [DecidableEq P]

/-- A finite GP estimate. n and h are real to allow exact powers and
    nonintegral thresholds. For the application d is shortest axis size.
    The large layer needs a separate actual incidence bound. -/
theorem global_bound (S : Finset C) (d : C → ℝ) (D : ℕ) {n K h M : ℝ}
    (hh : 1 ≤ h) (hk : 0 ≤ K) (hm : 0 ≤ M) (hd : ∀ x ∈ S, h ≤ d x)
    (big : PoleTable C P T) (hb : big.Valid (thick S d n) M)
    (hw : (big.tickets.card : ℝ) ≤ K*n)
    (hs : ∀ j, (thin S d n h j).Nonempty →
      ∃ (q : Timeline T) (e : Timeline.Events C) (g : PoleTable C P T),
        SmallLayer (thin S d n h j) q e g D n K (scale h j)) :
    (S.card : ℝ) ≤ Real.sqrt (M*(2*(K*n))^3) +
      2 * (depthFactor D * ((K+1)*n^2)) / h^((1:ℝ)/3) := by
  obtain ⟨N,hN⟩ := sum_layers S d (n := n) hh hd
  have ha : 0 ≤ depthFactor D * ((K+1)*n^2) := by unfold depthFactor; positivity
  refine hN.trans (add_le_add (PoleTable.local_bound hb hm hw)
    (octave_bound (v := fun j => ((thin S d n h j).card : ℝ)) hh ha ?_ N))
  intro j
  by_cases hj : (thin S d n h j).Nonempty
  · obtain ⟨q,e,g,H⟩ := hs j hj
    exact small_layer_bound (scale_ge_one hh j) H
  · rw [not_nonempty_iff_eq_empty.mp hj,card_empty,Nat.cast_zero,zero_mul]
    exact ha

#print axioms scale_ge_one
#print axioms first_scale
#print axioms next_scale
#print axioms scale_cover
#print axioms sum_layers
#print axioms octaves
#print axioms octave_bound
#print axioms global_bound

end
end OrchardAudit86.GP
