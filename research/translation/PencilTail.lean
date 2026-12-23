import research.translation.CubeQuantization
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}
open Filter Topology
variable {P : ℕ → Finset Point} {B : ℕ → Finset Homogeneous} {X : ℕ → Finset Point}

/-- No restriction on the size of the set of centres. -/
def UniformTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t N : ℕ, ∀ H : Finset Homogeneous, N ≤ H.card → Parent H →
    ∀ E : Finset Point, (∀ p ∈ E, lift p ∉ H ∧ (t:ℝ)*Real.sqrt H.card < (rays H p).card) →
      (incidence H E:ℝ) ≤ ε * H.card

theorem UniformTail.sparse (tail : UniformTail) : SparseSum := by
  intro B X sp
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (by positivity),fun ε hε => ?_⟩
  obtain ⟨t,N,h⟩ := tail (ε/2) (by positivity)
  have l := sp.2.2.const_mul (t:ℝ)
  rw [mul_zero] at l
  filter_upwards [sp.1.eventually (eventually_ge_atTop (max N 1)),sp.2.1,
    l.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with i big a s
  let f := fun p => (t:ℝ)*Real.sqrt (B i).card < (rays (B i) p).card
  have heavy := h _ ((le_max_left _ _).trans big) a.1 ((X i).filter f)
    fun p hp => ⟨a.2 p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have z : (0:ℝ) < (B i).card := by exact_mod_cast (show 0 < (B i).card by omega)
  have v := Real.sqrt_pos.mpr z
  have low : (incidence (B i) ((X i).filter fun p => ¬ f p):ℝ) < ε/2 * (B i).card := by
    rw [incidence,Nat.cast_sum]
    apply lt_of_le_of_lt (sum_le_card_nsmul _ _ ((t:ℝ)*Real.sqrt (B i).card)
      fun p hp => le_of_not_gt (mem_filter.mp hp).2)
    rw [nsmul_eq_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity))
    rw [← mul_div_assoc,div_lt_iff₀ v] at s
    have u := mul_lt_mul_of_pos_right s v
    rw [mul_assoc (ε/2),Real.mul_self_sqrt z.le] at u
    linarith only [u]
  rw [div_lt_iff₀ z]
  unfold incidence at heavy low ⊢
  rw [← sum_filter_add_sum_filter_not (X i) f,Nat.cast_add]
  linarith only [heavy,low]

theorem high_size {t : ℕ} (ht : 0 < t) (hm : 0 < H.card)
    (hi : ∀ p ∈ E, (t:ℝ)*Real.sqrt H.card < (rays H p).card)
    (cap : incidence H E ≤ H.card) :
    (E.card:ℝ) / Real.sqrt H.card ≤ (t:ℝ)⁻¹ := by
  have z : (0:ℝ) < H.card := by exact_mod_cast hm
  have l : (E.card:ℝ)*((t:ℝ)*Real.sqrt H.card) ≤ (H.card:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr cap)
    rw [incidence,Nat.cast_sum,← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun p hp => (hi p hp).le
  rw [← one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr z) (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr z)
  rw [one_mul,Real.mul_self_sqrt z.le,mul_assoc]
  exact l

theorem SparseSum.tail (s : SparseSum) : UniformTail := by
  intro ε hε
  by_contra! bad
  have aux (i : ℕ) : ∃ H : Finset Homogeneous, ∃ F : Finset Point,
      i ≤ H.card ∧ Parent H ∧ (∀ p ∈ F, lift p ∉ H ∧
        (i:ℝ)*Real.sqrt H.card < (rays H p).card) ∧ incidence H F ≤ H.card ∧
      (ε*H.card < (incidence H F:ℝ) ∨ H.card ≤ 48*incidence H F) := by
    obtain ⟨H,m,par,E,off,b⟩ := bad i (max i 111000)
    obtain ⟨F,sub,u,v⟩ := clip par ((le_max_right _ _).trans m)
      (E := E) fun p hp => (off p hp).1
    refine ⟨H,F,(le_max_left _ _).trans m,par,fun p hp => off _ (sub hp),by omega,?_⟩
    rcases v with eq|g
    · rw [eq] at b; exact Or.inl b
    exact Or.inr g
  choose B X h using aux
  have sp : Sparse B X := by
    refine ⟨tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun i hi =>
      hi.trans (h i).1,Eventually.of_forall fun i =>
        ⟨(h i).2.1,fun p hp => ((h i).2.2.1 p hp).1⟩,?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      (Eventually.of_forall fun i => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact high_size hi (hi.trans_le (h i).1) (fun p hp => ((h i).2.2.1 p hp).2) (h i).2.2.2.1
  obtain ⟨i,hi,l⟩ := ((eventually_gt_atTop 0).and ((s _ _ sp).eventually
    (gt_mem_nhds (show (0:ℝ) < min ε (1/48) by positivity)))).exists
  have z : (0:ℝ) < (B i).card := by exact_mod_cast hi.trans_le (h i).1
  rw [div_lt_iff₀ z] at l
  rcases (h i).2.2.2.2 with a|a
  · exact a.not_ge (l.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) z.le))
  have k := l.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) z.le)
  linarith only [k,show ((B i).card:ℝ) ≤ 48*(incidence (B i) (X i):ℝ) by exact_mod_cast a]

theorem sparse_iff_tail : SparseSum ↔ UniformTail := ⟨SparseSum.tail,UniformTail.sparse⟩
#print axioms sparse_iff_tail

end Spectrum
end Orchard.RealRows.TheoremC
