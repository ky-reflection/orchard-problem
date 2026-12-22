import research.translation.Lemniscate

/-!
Follow the first zero of each multiple on the positive real arc.
This produces a point of exact order 2m with m-th multiple T, without
using an analytic uniformization or a classification of Lie groups.
-/
noncomputable section
open scoped Classical
namespace Orchard.RealRows.Lemniscate
open Set ProjectiveCubic

def ordinate (x : ℝ) := Real.sqrt (1-x^4)

def walk : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (0,1)
  | i+1, x =>
    let (u,v) := walk i x
    (X x (ordinate x) u v, Y x (ordinate x) u v)

def u (i : ℕ) (x : ℝ) := (walk i x).1
def v (i : ℕ) (x : ℝ) := (walk i x).2

theorem step_u (i : ℕ) (x : ℝ) :
    u (i+1) x = X x (ordinate x) (u i x) (v i x) := by simp [u,v,walk]
theorem step_v (i : ℕ) (x : ℝ) :
    v (i+1) x = Y x (ordinate x) (u i x) (v i x) := by simp [u,v,walk]

@[simp] theorem u_zero (x : ℝ) : u 0 x = 0 := rfl
@[simp] theorem v_zero (x : ℝ) : v 0 x = 1 := rfl
@[simp] theorem u_one (x : ℝ) : u 1 x = x := by simp [step_u,X]
@[simp] theorem v_one (x : ℝ) : v 1 x = ordinate x := by simp [step_v,Y]

theorem continuous_walk (i : ℕ) : Continuous (u i) ∧ Continuous (v i) := by
  induction i with
  | zero => exact ⟨continuous_const,continuous_const⟩
  | succ i ih =>
    have h₁ := ih.1
    have h₂ := ih.2
    have h₃ : Continuous ordinate := Real.continuous_sqrt.comp (by fun_prop : Continuous (fun x : ℝ => 1-x^4))
    constructor
    · simp_rw [show u (i+1) = fun x => X x (ordinate x) (u i x) (v i x) from funext (step_u i),X]
      fun_prop (disch := intro x; exact (denom x (u i x)).ne')
    · simp_rw [show v (i+1) = fun x => Y x (ordinate x) (u i x) (v i x) from funext (step_v i),Y]
      fun_prop (disch := intro x; exact pow_ne_zero 2 (denom x (u i x)).ne')

theorem at_zero (i : ℕ) : u i 0 = 0 ∧ v i 0 = 1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => simp [step_u,step_v,ih,X,Y,ordinate]

theorem on_arc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) :
    (v i x)^2 + (u i x)^4 = 1 := by
  have he : x^4 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hor : (ordinate x)^2 + x^4 = 1 := by
    rw [ordinate,Real.sq_sqrt (by linarith)]
    ring
  induction i with
  | zero => norm_num
  | succ i ih => rw [step_v,step_u]; exact invariant hor ih

theorem pos_u {i : ℕ} {x : ℝ} (hx : 0 < x) (hi : 0 < i)
    (h : ∀ j < i, 0 < v j x) : 0 < u i x := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : i = 0
    · simpa [he] using hx
    have h₁ := ih (by omega) fun j hj => h j (by omega)
    have h₂ := h i (by omega)
    have h₃ := h 1 (by omega)
    rw [v_one] at h₃
    rw [step_u,X]
    positivity

theorem first_zero {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hc : Continuous f)
    (h₀ : 0 < f 0) (h₁ : f r ≤ 0) :
    ∃ t ∈ Ioc 0 r, f t = 0 ∧ ∀ x ∈ Ico 0 t, 0 < f x := by
  let Z := Icc (0:ℝ) r ∩ f ⁻¹' {0}
  have hz : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hr.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f r) (f 0) from ⟨h₁,h₀.le⟩)
  obtain ⟨t,⟨ht,ht'⟩,hmin⟩ := hz.exists_isLeast ⟨s,hs,he⟩
  change f t = 0 at ht'
  refine ⟨t,⟨lt_of_le_of_ne ht.1 (by intro h; subst t; exact h₀.ne' ht'),ht.2⟩,ht',?_⟩
  intro x hx
  by_contra! hh
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1 hc.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f 0) from ⟨hh,h₀.le⟩)
  exact (hy.2.trans_lt hx.2).not_ge (hmin ⟨⟨hy.1,hy.2.trans (hx.2.le.trans ht.2)⟩,he⟩)

theorem division (m : ℕ) (hm : 0 < m) :
    ∃ t ∈ Ioc (0:ℝ) 1, v m t = 0 ∧ (∀ j < m, 0 < v j t) ∧
      ∀ x ∈ Ico 0 t, ∀ j ≤ m, 0 < v j x := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = 0
    · subst m
      refine ⟨1,⟨one_pos,le_rfl⟩,by norm_num [ordinate],?_,?_⟩
      · intro j hj
        rw [show j = 0 by omega,v_zero]
        exact one_pos
      intro x hx j hj
      rcases (show j = 0 ∨ j = 1 by omega) with h|h
      · rw [h,v_zero]; exact one_pos
      rw [h,v_one,ordinate,Real.sqrt_pos]
      exact sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by decide))
    obtain ⟨r,hr,hv,h₁,h₂⟩ := ih (by omega)
    have hu := pos_u hr.1 (by omega : 0 < m) h₁
    have neg : v (m+1) r < 0 := by
      rw [step_v,Y,hv,mul_zero,zero_mul,zero_sub]
      have := hr.1
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    obtain ⟨t,ht,ht',hlt⟩ := first_zero hr.1 (continuous_walk _).2
      (by rw [(at_zero (m+1)).2]; exact one_pos) neg.le
    have hs : t < r := lt_of_le_of_ne ht.2 (by intro h; rw [h] at ht'; exact neg.ne ht')
    refine ⟨t,⟨ht.1,hs.le.trans hr.2⟩,ht',fun j hj => h₂ t ⟨ht.1.le,hs⟩ j (by omega),?_⟩
    intro x hx j hj
    rcases hj.eq_or_lt with he|he
    · rw [he]; exact hlt x hx
    exact h₂ x ⟨hx.1,hx.2.trans hs⟩ j (by omega)

#print axioms division
theorem real_order (m : ℕ) (hm : 0 < m) :
    ∃ P : Pt curve, addOrderOf P = 2*m ∧ m • P = T := by
  obtain ⟨t,ht,hz,hprev,_⟩ := division m hm
  have hin : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have harc : (ordinate t)^2+t^4 = 1 := by simpa using on_arc hin 1
  obtain ⟨P,hP⟩ := exists_at ht.1 harc
  have track (i : ℕ) (hi : 0 < i) (him : i ≤ m) : At (i • P) (u i t) (v i t) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i = 0
      · subst i
        simpa using hP
      have hi' : 0 < i := by omega
      have hu := pos_u ht.1 hi' (fun j hj => hprev j (by omega))
      have ha := hprev 1 (by omega)
      rw [v_one] at ha
      have h : 0 ≤ v (i+1) t := by
        rcases him.eq_or_lt with e|e
        · rw [e,hz]
        exact (hprev _ e).le
      rw [step_v] at h
      rw [succ_nsmul',step_u,step_v]
      exact add_at hP (ih hi' (by omega)) ht.1 hu ha (hprev i (by omega)) harc
        (on_arc hin i) h
  have hpositive := pos_u ht.1 hm hprev
  have hu : u m t = 1 := by
    have h := on_arc hin m
    rw [hz] at h
    have h₂ : (u m t)^2 = 1 := by nlinarith [sq_nonneg (u m t)]
    nlinarith
  have hT : m • P = T := by
    have h := track m hm le_rfl
    rw [hz,hu] at h
    exact h.unique at_T
  have hzero : (2*m) • P = 0 := by rw [mul_smul,hT,T_two]
  have hne (i : ℕ) (hi : 0 < i) (him : i ≤ m) : i • P ≠ 0 :=
    (track i hi him).ne_zero (pos_u ht.1 hi fun j hj => hprev _ (by omega))
  refine ⟨P,(addOrderOf_eq_iff (by omega : 0 < 2*m)).mpr ⟨hzero,?_⟩,hT⟩
  intro i hi hi'
  by_cases h : i ≤ m
  · exact hne i hi' h
  intro he
  apply hne (2*m-i) (by omega) (by omega)
  rw [← Nat.sub_add_cancel hi.le,add_smul,he,add_zero] at hzero
  exact hzero

#print axioms real_order

end Orchard.RealRows.Lemniscate
