import research.translation.CutCells
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

variable {a b : ℝ} {f g h : ℝ → ℝ}

theorem sign (hf : ContinuousOn f (Ioo a b)) (s : Stable (Ioo a b) f) :
    (∀ x ∈ Ioo a b, 0 ≤ f x) ∨ ∀ x ∈ Ioo a b, f x ≤ 0 := by
  rcases s with z|n
  · exact Or.inl fun x hx => (z _ hx).ge
  by_cases u : ∀ x ∈ Ioo a b, 0 ≤ f x
  · exact .inl u
  push Not at u
  obtain ⟨x,hx,l⟩ := u
  right
  intro y hy
  by_contra! v
  obtain ⟨w,m,e⟩ := isPreconnected_Ioo.intermediate_value hx hy hf ⟨l.le,v.le⟩
  exact n _ m e

theorem monotone (d : ∀ x ∈ Ioo a b, HasDerivAt g (h x) x)
    (c : ContinuousOn h (Ioo a b)) (s : Stable (Ioo a b) h) :
    MonotoneOn g (Ioo a b) ∨ AntitoneOn g (Ioo a b) := by
  have diff : DifferentiableOn ℝ g (Ioo a b) :=
    fun x hx => (d _ hx).differentiableAt.differentiableWithinAt
  rcases sign c s with z|z
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) diff.continuousOn
      (diff.mono interior_subset) (fun x hx => ?_)
    rw [(d _ (interior_subset hx)).deriv]; exact z _ (interior_subset hx)
  right
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) diff.continuousOn
    (diff.mono interior_subset) (fun x hx => ?_)
  rw [(d _ (interior_subset hx)).deriv]
  exact z _ (interior_subset hx)

def radius (a b x r : ℝ) := a ≤ x-r ∧ x+r ≤ b

theorem middle_step {x r M : ℝ} (pos : 0 < r) (m : radius a b x r)
    (d : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (mono : MonotoneOn g (Ioo a b) ∨ AntitoneOn g (Ioo a b))
    (bound : ∀ t, radius a b t (r/2) → |f t| ≤ M) :
    |g x| ≤ 4*M/r := by
  obtain ⟨u,v⟩ := m
  have inside : ∀ t ∈ Icc (x-r/2) (x+r/2), t ∈ Ioo a b := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have small : ∀ t ∈ Icc (x-r/2) (x+r/2), |f t| ≤ M := by
    intro t ht; apply bound; constructor <;> linarith [ht.1,ht.2]
  have l : x-r/2 < x := by linarith
  have r' : x < x+r/2 := by linarith
  have mean (y z) (L : x-r/2 ≤ y) (R : z ≤ x+r/2) (gap : z-y = r/2) :
      ∃ t ∈ Ioo y z, |g t| ≤ 4*M/r := by
    have yz : y < z := by linarith
    have sub := Icc_subset_Icc L R
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g yz
      (fun t h => (d _ (inside t (sub h))).continuousAt.continuousWithinAt)
      (fun t h => d _ (inside t (sub (Ioo_subset_Icc_self h))))
    refine ⟨t,ht,?_⟩
    rw [e,gap,abs_div,abs_of_pos (by positivity : 0 < r/2),div_le_div_iff₀ (by positivity) pos]
    have j := (abs_sub _ _).trans (add_le_add (small _ (sub (right_mem_Icc.mpr yz.le)))
      (small _ (sub (left_mem_Icc.mpr yz.le))))
    nlinarith only [mul_le_mul_of_nonneg_right j pos.le]
  obtain ⟨y,hy,ey⟩ := mean (x-r/2) x le_rfl r'.le (by ring)
  obtain ⟨z,hz,ez⟩ := mean x (x+r/2) l.le le_rfl (by ring)
  have a₁ := inside y ⟨hy.1.le,(hy.2.trans r').le⟩
  have a₂ := inside x ⟨l.le,r'.le⟩
  have a₃ := inside z ⟨(l.trans hz.1).le,hz.2.le⟩
  rw [abs_le] at ey ez ⊢
  rcases mono with p|p
  · exact ⟨ey.1.trans (p a₁ a₂ hy.2.le),(p a₂ a₃ hz.1.le).trans ez.2⟩
  exact ⟨ez.1.trans (p a₂ a₃ hz.1.le),(p a₁ a₂ hy.2.le).trans ey.2⟩

theorem budget {F : ℕ → ℝ → ℝ} (base : ∀ x ∈ Ioo a b, |F 0 x| ≤ 1)
    (jet : ∀ k < 10, ∀ x ∈ Ioo a b, HasDerivAt (F k) (F (k+1) x) x)
    (mono : ∀ k, 1 ≤ k → k ≤ 9 → MonotoneOn (F k) (Ioo a b) ∨ AntitoneOn (F k) (Ioo a b))
    {k : ℕ} (hk : k ≤ 9) {x r : ℝ} (p : 0 < r) (m : radius a b x r) :
    |F k x| ≤ (4096/r)^k := by
  induction k generalizing x r with
  | zero =>
    rw [pow_zero]
    exact base x ⟨by linarith [m.1],by linarith [m.2]⟩
  | succ k ih =>
    apply (middle_step p m (jet k (by omega)) (mono _ (by omega) hk)
      (fun t h => ih (by omega) (by positivity) h)).trans
    rw [show (4096:ℝ)/(r/2) = 2*(4096/r) by ring,mul_pow,pow_succ]
    have c : (2:ℝ)^k ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
    field_simp
    nlinarith

end Orchard.ZeroCount
