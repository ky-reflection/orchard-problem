import research.translation.PencilPower
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum

/-- Uniform over all parents, including their projective points at infinity. -/
theorem ray_power : ∃ C : ℕ, ∀ H : Finset Homogeneous, Parent H →
    ∀ p : Point, lift p ∉ H → (rays H p).card^36 ≤ C * H.card^17 := by
  obtain ⟨C,h⟩ := Orchard.ZeroCount.grid_power
  refine ⟨C,?_⟩
  rintro _ ⟨K,o,B,ne,cl,rfl⟩ p hp
  let _ := asGroup o (medial K)
  rw [card_image_of_injective _ (show Function.Injective (@Pt.rep K) from fun _ _ e => Pt.ext e)]
  exact (Nat.pow_le_pow_left (card_le_card (rays_marks hp)) 36).trans
    (h B (gridClosed_of_completion o cl) ne p)

/-- Uniform little-oh in integer form, with arbitrary amplification t. -/
theorem ray_saving (t : ℕ) : ∃ N : ℕ, ∀ H : Finset Homogeneous, N ≤ H.card → Parent H →
    ∀ p : Point, lift p ∉ H → (t * (rays H p).card)^2 ≤ H.card := by
  obtain ⟨C,h⟩ := ray_power
  refine ⟨t^36*C,?_⟩
  intro H hn par p hp
  have b : ((t * (rays H p).card)^2)^18 ≤ H.card^18 := by
    rw [← pow_mul,show 2*18 = 36 by decide,mul_pow]
    apply (Nat.mul_le_mul_left _ (h H par p hp)).trans
    rw [← mul_assoc,show H.card^18 = H.card*H.card^17 by ring]
    exact Nat.mul_le_mul_right _ hn
  exact le_of_not_gt fun a => b.not_gt (Nat.pow_lt_pow_left a (by decide))

/-- No size restriction on E. Each centre is charged separately. -/
theorem incidence_saving (t : ℕ) : ∃ N : ℕ, ∀ H : Finset Homogeneous, N ≤ H.card → Parent H →
    ∀ E : Finset Point, (∀ p ∈ E, lift p ∉ H) →
    (t:ℝ) * incidence H E ≤ E.card * Real.sqrt H.card := by
  obtain ⟨N,u⟩ := ray_saving t
  refine ⟨N,?_⟩
  intro H hn par E off
  rw [incidence,Nat.cast_sum,mul_sum,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => Real.le_sqrt_of_sq_le ?_
  exact_mod_cast u H hn par p (off p hp)

theorem linear_power_bound : PowerBound 1 1 := by
  obtain ⟨N,u⟩ := incidence_saving 1
  refine ⟨1,max 1 N,?_⟩
  intro H hn par E off _
  have a := u H ((le_max_right _ _).trans hn) par E off
  rw [Nat.cast_one,one_mul] at a
  have h : 0 < (H.card:ℝ) := by exact_mod_cast (le_max_left 1 N).trans hn
  rw [pow_one,pow_one,one_mul,div_le_div_iff₀ h (Real.sqrt_pos.mpr h)]
  apply (mul_le_mul_of_nonneg_right a (Real.sqrt_pos.mpr h).le).trans
  rw [mul_assoc,Real.mul_self_sqrt h.le]

/-- At the critical size of the exterior set, even the sum with
multiplicity is negligible. No defect or deletion hypothesis is used. -/
theorem critical_incidence {B : ℕ → Finset Homogeneous} {X : ℕ → Finset Point}
    {L : ℝ} (sizes : Tendsto (fun i => (B i).card) atTop atTop)
    (ok : ∀ᶠ i in atTop, Parent (B i) ∧ ∀ p ∈ X i, lift p ∉ B i)
    (bound : ∀ᶠ i in atTop, ((X i).card:ℝ) ≤ L * Real.sqrt (B i).card) :
    Tendsto (fun i => (incidence (B i) (X i):ℝ)/(B i).card) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (by positivity),fun ε he => ?_⟩
  obtain ⟨t,ht⟩ := exists_nat_gt (max 0 (L/ε))
  obtain ⟨N,h⟩ := incidence_saving t
  have tp : 0 < (t:ℝ) := (le_max_left _ _).trans_lt ht
  have lt := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt ht)
  filter_upwards [sizes.eventually (eventually_ge_atTop (max 1 N)),ok,bound] with i n p x
  have m : 0 < ((B i).card:ℝ) := by exact_mod_cast (show 0 < (B i).card by omega)
  rw [div_lt_iff₀ m]
  apply lt_of_mul_lt_mul_left _ tp.le
  apply lt_of_le_of_lt (h _ ((le_max_right _ _).trans n) p.1 _ p.2)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right x (Real.sqrt_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt m.le,← mul_assoc]
  exact mul_lt_mul_of_pos_right lt m

variable {P : ℕ → Finset Point}

theorem canonical_cap (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ k : ℕ, Cap (P i) (model (P i)) k ∧ (k:ℝ) ≤ 2*scale (P i) := by
  obtain ⟨sp,h⟩ := canonical_sparse sizes small
  obtain ⟨N,u⟩ := ray_saving 1
  filter_upwards [sp.1.eventually (eventually_ge_atTop N),sp.2.1,h] with i a b c
  refine ⟨⌊Real.sqrt (model (P i)).card⌋₊,?_,(Nat.floor_le (by positivity)).trans (sqrt_half c)⟩
  intro p hp
  apply (card_le_card (deletion b.1 hp).1).trans
  apply Nat.le_floor
  apply Real.le_sqrt_of_sq_le
  have z := u _ a b.1 p (b.2 p hp)
  rw [one_mul] at z
  exact_mod_cast z

/-- Subcritical canonical quantization and exact integer readout. -/
theorem subcritical (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, (weight (P i):ℤ) = round (2*(defects (P i):ℝ)/(P i).card)-2 :=
  quantization_of_cap sizes small (canonical_cap sizes small)

theorem weighted : Weighted := fun _ hn hd => (subcritical hn hd).1
theorem scalar : Scalar := weighted.scalar
theorem sparse_sum : SparseSum := linear_power_bound.sparse (by decide) (by decide)
theorem uniform_tail : UniformTail := sparse_sum.tail

#print axioms ray_power
#print axioms subcritical
#print axioms scalar
#print axioms sparse_sum
#print axioms uniform_tail

end Spectrum
end Orchard.RealRows.TheoremC
