import triples.orchard_weights

/- Weighted incidence inequality on finite 0/1 matrices.
   No assumptions on a price, interval, or choice of a largest curve. -/
namespace OrchardIncidence
open OrchardLosses
variable {α β : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

structure Matrix (C : List α) (P : List β) (a : α → Int) (m : α → β → Int) : Prop where
  nodup : C.Nodup
  size : ∀ i ∈ C, total P (m i) = a i
  binary : ∀ i ∈ C, ∀ p ∈ P, m i p = 0 ∨ m i p = 1
  inter : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → total P (fun p => m i p*m j p) ≤ 9

def load (C : List α) (m : α → β → Int) (w : α → Int) (p : β) :=
  total C (fun j => w j*m j p)

theorem cons_sum (i : α) (C : List α) (f : α → Int) :
    total (i::C) f = f i + total C f := by simp [total]

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : x ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg (by omega) (by omega)

-- The same identity gives both moments and the incidence sum on one row.
theorem against (P : List β) (C : List α) (m : α → β → Int)
    (w : α → Int) (g : β → Int) :
    total P (fun p => g p * load C m w p) =
      total C (fun i => w i * total P (fun p => g p*m i p)) := by
  rw [show (fun i => w i * total P (fun p => g p*m i p)) =
      fun i => total P (fun p => w i * (g p*m i p)) by funext; rw [sum_scale]]
  rw [swap C P (fun i p => w i * (g p*m i p))]
  apply total_eq
  intro p _
  unfold load
  rw [← sum_scale]
  exact total_eq C (fun _ _ => by grind)

variable {C : List α} {P : List β} {m : α → β → Int} {a w : α → Int}
  {c T : Int}

theorem one_row (h : Matrix C P a m) (hw : ∀ i ∈ C, 0 ≤ w i)
    (i : α) (hi : i ∈ C) :
    total P (fun p => m i p * load C m w p) ≤ 9*total C w + (a i-9)*w i := by
  classical
  have he := List.perm_cons_erase hi
  have hd : total P (fun p => m i p*m i p) = a i := by
    rw [← h.size i hi]
    apply total_eq
    intro p hp
    rcases h.binary i hi p hp with e|e <;> simp [e]
  rw [against, total_perm he, total_perm he w, cons_sum, cons_sum, hd]
  have hr : total (C.erase i) (fun j => w j * total P (fun p => m i p*m j p)) ≤
      9*total (C.erase i) w := by
    rw [← sum_scale]
    apply total_le
    intro j hj
    have hj' := List.mem_of_mem_erase hj
    have ne : i ≠ j := by rintro rfl; exact h.nodup.not_mem_erase hj
    rw [Int.mul_comm 9]
    exact Int.mul_le_mul_of_nonneg_left (h.inter i hi j hj' ne) (hw j hj')
  have e : 9*(w i+total (C.erase i) w)+(a i-9)*w i =
      w i*a i+9*total (C.erase i) w := by grind
  rw [e]
  exact Int.add_le_add_left hr _

def energy (a w : α → Int) (i : α) := (a i-9)*(w i*w i)

structure Weights (C : List α) (a w : α → Int) (c T : Int) : Prop where
  positive : ∀ i ∈ C, 9 < a i
  scale : 0 < c
  nn : 0 ≤ T
  fixed : T = 9*total C w
  values : ∀ i ∈ C, 0 ≤ w i ∧ (a i-9)*w i = max 0 (1000*a i*c-T)

theorem linearise (h : Weights C a w c T) (i : α) (hi : i ∈ C) :
    w i*(T+(a i-9)*w i) = (1000*c)*(w i*a i) := by
  obtain ⟨_,h₁⟩ := h.values i hi
  by_cases e : 0 ≤ 1000*a i*c-T
  · rw [h₁, show max 0 (1000*a i*c-T) = 1000*a i*c-T by omega]; grind
  have e₁ : (a i-9)*w i = 0 := by omega
  by_cases hw : w i = 0
  · simp [hw]
  have : a i-9 = 0 := (Int.mul_eq_zero.mp e₁).resolve_right hw
  have := h.positive i hi
  omega

theorem moments (h : Matrix C P a m) (hw : Weights C a w c T) :
    total C (fun i => w i * a i) ≤ 1000*c*(P.length:Int) := by
  let l := load C m w
  have h₁ : total P l = total C (fun i => w i * a i) := by
    have h' := against P C m w (fun _ => 1)
    simp only [Int.one_mul] at h'
    unfold l
    rw [h']
    exact total_eq C (fun i hi => by rw [h.size i hi])
  have h₂ : total P (fun p => l p*l p) ≤ (1000*c)*total C (fun i => w i * a i) := by
    change total P (fun p => l p * load C m w p) ≤ _
    rw [against, ← sum_scale]
    apply total_le
    intro i hi
    rw [← linearise hw i hi]
    apply Int.mul_le_mul_of_nonneg_left _ (hw.values i hi).1
    have hu := one_row h (fun j hj => (hw.values j hj).1) i hi
    rw [← hw.fixed] at hu
    refine Int.le_trans (Int.le_of_eq ?_) hu
    apply total_eq
    intro p _
    exact Int.mul_comm _ _
  let k := 1000*c
  have hk : 0 < k := by have := hw.scale; unfold k; omega
  have hv : 0 ≤ total P (fun p => l p*l p-2*k*l p+k*k) := by
    apply sum_nn
    intro p _
    rw [show l p*l p-2*k*l p+k*k = (l p-k)*(l p-k) by grind]
    exact sq_nonneg _
  rw [total_add, sum_sub, sum_scale, total_const, h₁] at hv
  apply Int.le_of_mul_le_mul_left _ hk
  rw [show k*(1000*c*(P.length:Int)) = P.length*(k*k) by unfold k; grind]
  rw [Int.mul_assoc 2] at hv
  change _ ≤ k*_ at h₂
  omega

theorem incidence (h : Matrix C P a m) (hw : Weights C a w c T) :
    9*total C (energy a w) + T*T ≤ 9000000*P.length*(c*c) := by
  have h₁ : T*total C w + total C (energy a w) =
      (1000*c)*total C (fun i => w i*a i) := by
    rw [← sum_scale, ← total_add, ← sum_scale]
    apply total_eq
    intro i hi
    rw [← linearise hw i hi]
    unfold energy
    grind
  have hc := hw.scale
  have h₂ := Int.mul_le_mul_of_nonneg_left (moments h hw) (show 0 ≤ 1000*c by omega)
  have he : 9000000*(P.length:Int)*(c*c) = 9*(1000*c*(1000*c*(P.length:Int))) := by grind
  have ht : T*T = 9*(T*total C w) := by rw [hw.fixed]; grind
  omega

structure Certificate (C : List α) (a w : α → Int) (n c T : Int) : Prop
    extends Weights C a w c T where
  bound : 9*total C (energy a w)+T*T ≤ 9000000*n*(c*c)

theorem certificate (h : Matrix C P a m) (ha : ∀ i ∈ C, 9 < a i)
    {n : Int} (hn : (P.length:Int) ≤ n) :
    ∃ (w : α → Int) (c T : Int), Certificate C a w n c T := by
  obtain ⟨c,T,w,hc,ht,hf,hv⟩ := fixed_point C a ha
  have hw : Weights C a w c T := ⟨ha,hc,ht,hf,hv⟩
  exact ⟨w,c,T,hw,Int.le_trans (incidence h hw)
    (Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _))⟩

end OrchardIncidence
#print axioms OrchardIncidence.certificate
