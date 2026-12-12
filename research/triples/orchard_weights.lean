import triples.orchard_losses

/- An integer fixed point for the incidence weights. Every denominator
   is cleared uniformly and no continuity axiom is needed. -/
namespace OrchardIncidence
open OrchardLosses
variable {α β : Type}
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem sum_sub (C : List α) (f g : α → Int) :
    total C (fun i => f i - g i) = total C f - total C g := by
  induction C with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_scale (C : List α) (f : α → Int) (t : Int) :
    total C (fun i => t*f i) = t*total C f := by
  induction C with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

theorem sum_nn (C : List α) {f : α → Int} (h : ∀ i ∈ C, 0 ≤ f i) : 0 ≤ total C f := by
  have h' := total_le C (f:=fun _ => 0) h
  simpa only [total_const, Int.mul_zero] using h'

theorem swap (P : List β) (C : List α) (f : β → α → Int) :
    total P (fun p => total C (f p)) = total C (fun i => total P (fun p => f p i)) := by
  induction P with
  | nil =>
    have e : (fun i => total [] (fun p => f p i)) = fun _ => (0:Int) := by
      funext; simp [total]
    rw [e, total_const]
    simp [total]
  | cons p ps ih =>
    have e : (fun i => total (p::ps) (fun q => f q i)) =
        fun i => f p i + total ps (fun q => f q i) := by funext; simp [total]
    rw [e, total_add, ← ih]
    simp [total]

theorem clear_den (C : List α) (a : α → Int) (h : ∀ x ∈ C, 9 < a x) :
    ∃ (D : Int) (d : α → Int), 0 < D ∧ ∀ x ∈ C, 0 < d x ∧ (a x-9)*d x = D := by
  classical
  induction C with
  | nil => exact ⟨1,fun _ => 1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨D,d,hd,hh⟩ := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    have hx : 0 < a x-9 := by have := h x List.mem_cons_self; omega
    refine ⟨(a x-9)*D,fun i => if i=x then D else (a x-9)*d i,Int.mul_pos hx hd,?_⟩
    intro i hi
    by_cases e : i=x
    · subst i; simp [hd]
    simp only [ite_eq_right e]
    have hy := hh i ((List.mem_cons.mp hi).resolve_left e)
    exact ⟨Int.mul_pos hx hy.1,by rw [← hy.2]; grind⟩

def act (a f : α → Int) (s t : Int) (x : α) : Int :=
  if t < s*a x then f x else 0

def sumW (C : List α) (a f : α → Int) (s t : Int) := total C (act a f s t)
def sumA (C : List α) (a f : α → Int) (s t : Int) :=
  total C (fun x => a x*act a f s t x)

theorem line_sum (C : List α) (a f : α → Int) (s t v u : Int) :
    total C (fun x => (v*a x-u)*act a f s t x) =
      v*sumA C a f s t - u*sumW C a f s t := by
  unfold sumA sumW
  rw [← sum_scale, ← sum_scale, ← sum_sub]
  exact total_eq C (fun i _ => by grind)

theorem seek (C : List α) (a f : α → Int) (D : Int) (hd : 0 < D)
    (hn : ∀ x ∈ C, 0 ≤ a x ∧ 0 ≤ f x) (fuel : Nat)
    (s t : Int) (hs : 0 < s) (ht : 0 ≤ t)
    (h : t*(D+sumW C a f s t) < s*sumA C a f s t)
    (hc : sumW C a f s t ≤ fuel) :
    ∃ v u : Int, 0 < v ∧ 0 ≤ u ∧ u*(D+sumW C a f v u) = v*sumA C a f v u := by
  induction fuel generalizing s t with
  | _ =>
    let v := D+sumW C a f s t
    let u := sumA C a f s t
    have hv : 0 < v := by
      have hw : 0 ≤ sumW C a f s t := by
        apply sum_nn
        intro x hx
        unfold act
        have := (hn x hx).2
        split <;> omega
      unfold v
      omega
    have hu : 0 < u := by
      apply Classical.byContradiction
      intro he
      have hb := Int.mul_nonneg (Int.le_of_lt hs) (show 0 ≤ -u by omega)
      have hh := Int.mul_nonneg ht (Int.le_of_lt hv)
      rw [Int.mul_neg] at hb
      change t*v < s*u at h
      omega
    have next_le : ∀ x ∈ C, act a f v u x ≤ act a f s t x := by
      intro x hx
      have hf := (hn x hx).2
      unfold act
      split
      · rename_i hy
        rw [ite_eq_left (show t < s*a x by
          apply Classical.byContradiction
          intro hp
          have h₁ := Int.mul_le_mul_of_nonneg_right (show s*a x ≤ t by omega)
            (Int.le_of_lt hv)
          have h₂ := Int.mul_lt_mul_of_pos_left hy hs
          rw [show s*(v*a x) = s*a x*v by grind] at h₂
          change t*v < s*u at h
          omega)]
        exact Int.le_refl _
      · split <;> omega
    have h₁ : v*sumA C a f s t - u*sumW C a f s t ≤
        v*sumA C a f v u-u*sumW C a f v u := by
      rw [← line_sum, ← line_sum]
      apply total_le
      intro x hx
      unfold act
      by_cases ho : t < s*a x
      · rw [ite_eq_left ho]
        split
        · omega
        · rename_i hz
          have h₀ := Int.mul_nonneg (show 0 ≤ u-v*a x by omega) (hn x hx).2
          have he : (u-v*a x)*f x = -((v*a x-u)*f x) := by grind
          rw [Int.mul_zero]; omega
      · rw [ite_eq_right ho, Int.mul_zero]
        split
        · exact Int.mul_nonneg (by omega) (hn x hx).2
        · omega
    have h₂ : sumA C a f v u ≤ sumA C a f s t :=
      total_le C (fun x hx => Int.mul_le_mul_of_nonneg_left (next_le x hx) (hn x hx).1)
    change v*u-u*sumW C a f s t ≤ _ at h₁
    have hz : u*(D+sumW C a f v u) ≤ v*sumA C a f v u := by
      have he : v*u-u*sumW C a f s t = u*D := by unfold v; grind
      rw [Int.mul_add]; omega
    by_cases he : u*(D+sumW C a f v u) = v*sumA C a f v u
    · exact ⟨v,u,hv,Int.le_of_lt hu,he⟩
    have hlt : sumW C a f v u < sumW C a f s t := by
      apply Classical.byContradiction
      intro h'
      have h₃ := Int.mul_le_mul_of_nonneg_left
        (show v ≤ D+sumW C a f v u from Int.add_le_add_left (Int.le_of_not_gt h') D) (Int.le_of_lt hu)
      have h₄ := Int.mul_le_mul_of_nonneg_left h₂ (Int.le_of_lt hv)
      change v*sumA C a f v u ≤ v*u at h₄
      rw [Int.mul_comm v u] at h₄
      omega
    have hw : 0 ≤ sumW C a f v u := by
      apply sum_nn
      intro x hx
      unfold act
      have := (hn x hx).2
      split <;> omega
    first
    | omega
    | exact (by rename_i k ih; exact ih v u hv (Int.le_of_lt hu) (by omega) (by omega))

theorem fixed_point (C : List α) (a : α → Int) (ha : ∀ x ∈ C, 9 < a x) :
    ∃ (c T : Int) (w : α → Int), 0 < c ∧ 0 ≤ T ∧ T = 9*total C w ∧
      ∀ x ∈ C, 0 ≤ w x ∧ (a x-9)*w x = max 0 (1000*a x*c-T) := by
  obtain ⟨D,d,hd,hd'⟩ := clear_den C a ha
  let f := fun x => 9*d x
  have hn : ∀ x ∈ C, 0 ≤ a x ∧ 0 ≤ f x := by
    intro x hx
    have h₁ := ha x hx
    have h₂ := (hd' x hx).1
    unfold f
    omega
  have start : 0 ≤ sumA C a f 1 0 := by
    apply sum_nn
    intro x hx
    have h₁ := hn x hx
    apply Int.mul_nonneg h₁.1
    unfold act
    split <;> omega
  have root : ∃ s t : Int, 0 < s ∧ 0 ≤ t ∧
      t*(D+sumW C a f s t) = s*sumA C a f s t := by
    by_cases h : sumA C a f 1 0 = 0
    · exact ⟨1,0,by decide,by decide,by simp [h]⟩
    exact seek C a f D hd hn (sumW C a f 1 0).toNat 1 0
      (by decide) (by decide) (by omega) (by omega)
  obtain ⟨s,t,hs,ht,hr⟩ := root
  let w := fun x => 1000*d x*max 0 (s*a x-t)
  refine ⟨D*s,1000*D*t,w,Int.mul_pos hd hs,Int.mul_nonneg (by omega) ht,?_,?_⟩
  · have h₁ : 9*total C w = 1000*total C (fun x => (s*a x-t)*act a f s t x) := by
      rw [← sum_scale, ← sum_scale]
      apply total_eq
      intro x _
      unfold w act f
      split
      · rw [show max 0 (s*a x-t) = s*a x-t by omega]; grind
      · rw [show max 0 (s*a x-t) = 0 by omega]; grind
    rw [h₁, line_sum]
    rw [Int.mul_add] at hr
    have he : 1000*D*t = 1000*(t*D) := by grind
    omega
  · intro x hx
    have hp := (hd' x hx).1
    have he := (hd' x hx).2
    have hq : 0 ≤ 1000*d x := by omega
    refine ⟨Int.mul_nonneg hq (by omega),?_⟩
    unfold w
    have hid : (a x-9)*(1000*d x*max 0 (s*a x-t)) = 1000*D*max 0 (s*a x-t) := by
      rw [← he]; grind
    rw [hid]
    have ht' : 1000*a x*(D*s)-1000*D*t = 1000*D*(s*a x-t) := by grind
    rw [ht']
    by_cases h : 0 ≤ s*a x-t
    · rw [show max 0 (s*a x-t) = s*a x-t by omega]
      have := Int.mul_nonneg (show 0 ≤ 1000*D by omega) h
      omega
    · rw [show max 0 (s*a x-t) = 0 by omega, Int.mul_zero]
      have := Int.mul_nonneg (show 0 ≤ 1000*D by omega) (show 0 ≤ -(s*a x-t) by omega)
      rw [Int.mul_neg] at this
      omega

#print axioms OrchardIncidence.fixed_point
end OrchardIncidence
