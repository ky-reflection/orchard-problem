import Orchard.PencilPrimitive
noncomputable section
open Set Filter MeasureTheory intervalIntegral
namespace Orchard.ZeroCount.Edge

/-- A narrow continuous peak, bounded by 1 off an interval of length 1/M. -/
theorem peak (M : ℝ) (p : 1 ≤ M) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      f (1/2) = M ∧ (∫ x in (0:ℝ)..1, f x) ≤ 3 := by
  let f (x : ℝ) := max 1 (M*(1-2*M*|x-1/2|))
  have hp : 0 < M := by linarith
  have c : Continuous f := by unfold f; fun_prop
  refine ⟨f,c,fun x => lt_of_lt_of_le zero_lt_one (le_max_left _ _),by simp [f,p],?_⟩
  let r := 1/(2*M)
  have rp : 0 < r := by unfold r; positivity
  have h : r ≤ 1/2 := by unfold r; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have a : 0 ≤ 1/2-r := by linarith
  have b : 1/2-r ≤ 1/2+r := by linarith
  have d : 1/2+r ≤ 1 := by linarith
  have off (x) (hx : r ≤ |x-1/2|) : f x ≤ 1 := by
    have u := (div_le_iff₀ (show 0 < 2*M by positivity)).mp hx
    exact max_le le_rfl ((mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)).trans zero_le_one)
  have upper (x) : f x ≤ M := by
    apply max_le p
    exact mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity))
  have est {x y k : ℝ} (l : x ≤ y) (m : ∀ t ∈ Icc x y, f t ≤ k) :
      (∫ t in x..y, f t) ≤ (y-x)*k := by
    simpa using integral_mono_on (μ := volume) l (c.intervalIntegrable x y)
      (continuous_const.intervalIntegrable x y) m
  have L := est a (k := 1) (fun t ht => off t (by linarith [ht.2,neg_le_abs (t-1/2)]))
  have R := est d (k := 1) (fun t ht => off t (by linarith [ht.1,le_abs_self (t-1/2)]))
  have I := est b (k := M) (fun t _ => upper t)
  have e : 2*r*M = 1 := by unfold r; field_simp
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2+r))
    (c.intervalIntegrable _ 1),← integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2-r))
    (c.intervalIntegrable _ (1/2+r))]
  linarith

def up (f : ℝ → ℝ) (x : ℝ) := 1 + ∫ y in (0:ℝ)..x, f y

theorem der {f : ℝ → ℝ} (c : Continuous f) (x : ℝ) :
    HasDerivAt (up f) (f x) x :=
  (integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add 1

/-- Sign control through order ten does not control the tenth derivative
even at the midpoint. The determinant uses only orders zero through nine. -/
theorem tenth (A : ℝ) : ∃ F : ℕ → ℝ → ℝ,
    (∀ k < 10, ∀ x : ℝ, HasDerivAt (F k) (F (k+1) x) x) ∧
    (∀ k ≤ 10, ∀ x ∈ Ioo (0:ℝ) 1, 0 < F k x) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, |F 0 x| ≤ 1) ∧ A < F 10 (1/2) := by
  obtain ⟨f,c,p,e,h⟩ := peak (1+13*|A|) (by simp)
  let G (k : ℕ) := up^[k] f
  have step (k : ℕ) : G (k+1) = up (G k) := Function.iterate_succ_apply' up k f
  have reg (k : ℕ) : Continuous (G k) ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < G k x) ∧
      (∫ x in (0:ℝ)..1, G k x) ≤ 3+k := by
    induction k with
    | zero => exact ⟨c,fun x _ => p x,by simpa [G]⟩
    | succ k ih =>
      rw [step]
      have u : Continuous (up (G k)) := continuous_iff_continuousAt.mpr
        fun x => (der ih.1 x).continuousAt
      have pos (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 < up (G k) x :=
        add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hx.1
          (fun t ht => (ih.2.1 t ⟨ht.1,ht.2.trans hx.2⟩).le))
      have l (x) (hx : x ∈ Icc (0:ℝ) 1) : up (G k) x ≤ 1+(3+k) := by
        have w := integral_nonneg (μ := volume) hx.2
          (fun t ht => (ih.2.1 t ⟨hx.1.trans ht.1,ht.2⟩).le)
        have z := integral_add_adjacent_intervals (μ := volume) (ih.1.intervalIntegrable 0 x)
          (ih.1.intervalIntegrable x 1)
        unfold up
        linarith only [w,z,ih.2.2]
      refine ⟨u,pos,?_⟩
      have q := integral_mono_on (μ := volume) zero_le_one (u.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) l
      simp only [intervalIntegral.integral_const,sub_zero,one_smul] at q
      push_cast
      linarith
  refine ⟨fun k x => G (10-k) x / 13,?_,?_,?_,?_⟩
  · intro k hk x
    dsimp only
    rw [show 10-k = 10-(k+1)+1 by omega,step]
    exact (der (reg _).1 x).div_const _
  · intro k _ x hx
    exact div_pos ((reg _).2.1 x (Ioo_subset_Icc_self hx)) (by norm_num)
  · intro x hx
    have a : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
    have z : 0 < G 10 x := (reg 10).2.1 x a
    have w := integral_nonneg (μ := volume) hx.2.le
      (fun t ht => ((reg 9).2.1 t ⟨hx.1.le.trans ht.1,ht.2⟩).le)
    have j := integral_add_adjacent_intervals (μ := volume) ((reg 9).1.intervalIntegrable 0 x)
      ((reg 9).1.intervalIntegrable x 1)
    change |G 10 x / 13| ≤ 1
    rw [abs_of_pos (by positivity),show G 10 = up (G 9) from step 9,up]
    have b := (reg 9).2.2
    norm_num at b
    linarith only [w,j,b]
  · change A < f (1/2)/13
    rw [e]
    linarith [le_abs_self A]

end Orchard.ZeroCount.Edge
