import research.translation.CriticalHoles
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

theorem error_fraction (hn : 0 < S.card) {J : ℕ}
    (h : 2*defects S+J = (weight S+2)*S.card) :
    error S = -(J : ℝ)/S.card := by
  have z : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have r : 2*(defects S : ℝ)+J = (weight S+2 : ℝ)*S.card := by exact_mod_cast h
  rw [error,div_sub' z.ne']
  congr 1
  linarith

theorem spaced {c J : ℕ} (hn : 0 < S.card) (hc : 0 < c)
    (h : 2*defects S+J = (weight S+2)*S.card)
    (lo : 2*S.card ≤ 3*c*J) (hi : 10*c*J ≤ 9*S.card) :
    (∀ z : ℤ, 1 ≤ 10*(c : ℝ)*|2*(defects S : ℝ)/S.card - z|) ∧
    (c = 1 → round (2*(defects S : ℝ)/S.card) = (weight S : ℤ)+1) := by
  have z : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have v : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have a : 2*(S.card : ℝ) ≤ 3*c*J := by exact_mod_cast lo
  have b : 10*(c : ℝ)*J ≤ 9*S.card := by exact_mod_cast hi
  have e : 2/3 ≤ -(c:ℝ)*error S := by
    rw [error_fraction hn h,← mul_div_assoc,le_div_iff₀ z]
    linarith only [a]
  have f : -(c:ℝ)*error S ≤ 9/10 := by
    rw [error_fraction hn h,← mul_div_assoc,div_le_iff₀ z]
    linarith only [b]
  unfold error at e f
  constructor
  · intro m
    let x := 2*(defects S : ℝ)/S.card - m
    have l := mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ (c:ℝ) by positivity)
    have r := mul_le_mul_of_nonneg_left (neg_le_abs x) (show 0 ≤ (c:ℝ) by positivity)
    unfold x at l r
    rcases le_or_gt m ((weight S : ℤ)+1) with u|u
    · have k : (m:ℝ) ≤ (weight S:ℝ)+1 := by exact_mod_cast u
      have i := mul_le_mul_of_nonneg_left k (show 0 ≤ (c:ℝ) by positivity)
      linarith only [i,l,f,v]
    have k : (weight S:ℝ)+2 ≤ m := by exact_mod_cast (show (weight S:ℤ)+2 ≤ m by omega)
    have i := mul_le_mul_of_nonneg_left k (show 0 ≤ (c:ℝ) by positivity)
    linarith only [i,r,e]
  rintro rfl
  rw [round_eq_iff,Set.mem_Ico]
  push_cast at e f ⊢
  constructor <;> linarith only [e,f]

/-- For every fixed c ≥ 1 there are arbitrarily large genuine affine
examples with n³/(6c) ≤ D² ≤ n³/c, uniformly separated from every
integer in the normalized double defect. At c = 1 rounding is wrong. -/
theorem critical (c N : ℕ) (hc : 1 ≤ c) :
    ∃ S : Finset Point, N ≤ S.card ∧ 27 ≤ S.card ∧
      (∃ H, decodes S H ∧ S.image lift ⊆ H) ∧
      c*defects S^2 ≤ S.card^3 ∧ S.card^3 ≤ 6*c*defects S^2 ∧
      (∀ z : ℤ, 1 ≤ 10*(c:ℝ)*|2*(defects S:ℝ)/S.card-z|) ∧
      (c = 1 → round (2*(defects S:ℝ)/S.card) = (weight S:ℤ)+1) := by
  let k := N+60
  let m := 3*(c*k^2)+1
  have hk : 60 ≤ k := by unfold k; omega
  have kn : N ≤ k := by unfold k; omega
  have ck : k^2 ≤ c*k^2 := Nat.le_mul_of_pos_left _ hc
  have kk : 60*k ≤ k^2 := by nlinarith
  have mp : 1 ≤ m := by unfold m; omega
  have _ : NeZero m := ⟨by omega⟩
  have cop : Nat.Coprime 3 m := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,
      show m%3 = 1 by unfold m; omega]
    decide
  obtain ⟨S,H,p,sub,h,holes_eq,d,u⟩ := deletion_family m (2*k) cop (by unfold m; omega)
  have lo : 5*(c*k^2) ≤ S.card := by unfold m at h; omega
  have hi : S.card ≤ 6*(c*k^2) := by unfold m at h; omega
  have n : 27 ≤ S.card := by omega
  have e : (S.image lift \ H).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
  have de : decodes S H := by
    refine ⟨p,?_⟩
    rw [edits_eq,e,zero_add]
    unfold holes at holes_eq
    omega
  have w : weight S = 2*k := by rw [read_model n de,cost,holes_eq,outside,e]; omega
  have j : ∃ J, 2*defects S+J = (weight S+2)*S.card ∧ 4*k^2 ≤ J ∧ 2*J ≤ 9*k^2 := by
    rw [w]
    rw [mul_pow] at d u
    refine ⟨(2*k+2)*S.card-2*defects S,by omega,by omega,by omega⟩
  obtain ⟨J,hj,ja,jb⟩ := j
  have a : 2*S.card ≤ 3*c*J := by
    have t := Nat.mul_le_mul_left c ja
    linarith only [hi,t]
  have b : 10*c*J ≤ 9*S.card := by
    have t := Nat.mul_le_mul_left c jb
    linarith only [lo,t]
  refine ⟨S,by omega,n,⟨H,de,sub⟩,?_,?_,spaced (by omega) hc hj a b⟩
  · have v : defects S ≤ (k+1)*S.card := by rw [w] at hj; linarith only [hj,Nat.zero_le J]
    have l : c*(k+1)^2 ≤ S.card := (Nat.mul_le_mul_left c
      (show (k+1)^2 ≤ 5*k^2 by nlinarith)).trans (by linarith only [lo])
    apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left v 2)).trans
    rw [mul_pow,← mul_assoc,pow_succ' S.card 2]
    exact Nat.mul_le_mul_right _ l
  have v : k*S.card ≤ defects S := by
    rw [w] at hj
    have l : J ≤ c*J := Nat.le_mul_of_pos_left _ hc
    linarith only [hj,l,b]
  apply le_trans _ (Nat.mul_le_mul_left (6*c) (Nat.pow_le_pow_left v 2))
  rw [mul_pow,← mul_assoc,pow_succ' S.card 2]
  exact Nat.mul_le_mul_right _ (by linarith only [hi])

#print axioms critical

end Spectrum

end Orchard.RealRows.TheoremC
