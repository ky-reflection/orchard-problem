import research.translation.RayLoss
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

theorem pencil_count (par : Parent H) (hp : lift p ∉ H) {t : ℕ} (ht : 2 ≤ t) :
    2*t*(rays H p).card ≤ H.card + 6*t + t^3 := by
  obtain ⟨C,o,B,_,cl,rfl⟩ := par
  let _ := asGroup o (medial C)
  have h := (gridClosed_of_completion o cl).gridMarks_total p t
  have b := OrchardPencil.grid (GridTotal.mono (Int.ofNat_le.mpr
    (card_le_card (rays_marks hp))) h).grid (by omega)
  rw [card_image_of_injective _ (show Function.Injective (@Pt.rep C) from fun _ _ e => Pt.ext e)]
  have u : (2:ℤ)*t*(rays (B.image Pt.rep) p).card ≤ (B.card:ℤ) + 6*t + (t:ℤ)^3 := by
    nlinarith only [b,show (2:ℤ) ≤ t by omega,
      mul_nonneg (show 0 ≤ (t:ℤ) by omega) (show 0 ≤ (t:ℤ)-2 by omega)]
  exact_mod_cast u

theorem incidence_grid (par : Parent H) (off : ∀ p ∈ E, lift p ∉ H)
    {t : ℕ} (ht : 2 ≤ t) :
    2*t*incidence H E ≤ E.card * (H.card + 6*t + t^3) := by
  rw [incidence,mul_sum]
  exact sum_le_card_nsmul _ _ _ fun p hp => pencil_count par (off p hp) ht

/-- Balance the two grid costs using an integer cube root. -/
theorem incidence_cube (par : Parent H) (off : ∀ p ∈ E, lift p ∉ H) :
    incidence H E ^ 3 ≤ 4096 * E.card ^ 3 * H.card ^ 2 := by
  have pos : 0 < H.card := by
    obtain ⟨C,o,B,ne,_,rfl⟩ := par
    exact card_pos.mpr (ne.image _)
  have ex : ∃ t : ℕ, 2 ≤ t ∧ H.card ≤ t^3 :=
    ⟨H.card+2,by omega,by nlinarith [Nat.pow_le_pow_right (show 0 < H.card+2 by omega) (show (1:ℕ) ≤ 3 by decide)]⟩
  let t := Nat.find ex
  obtain ⟨ht,hm⟩ := Nat.find_spec ex
  change 2 ≤ t at ht
  change H.card ≤ t^3 at hm
  have u : t^3 ≤ 8 * H.card := by
    by_cases e : t = 2
    · rw [e]; omega
    have a := Nat.find_min ex (show t-1 < t by omega)
    have b : (t-1)^3 ≤ H.card := by omega
    calc
      _ ≤ (2*(t-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ b
  have w : 6*t ≤ 2*t^3 := by
    nlinarith [Nat.mul_le_mul_right t (show 4 ≤ t^2 by nlinarith)]
  have a := (incidence_grid par off ht).trans (Nat.mul_le_mul_left E.card
    (show H.card+6*t+t^3 ≤ 32*H.card by omega))
  have b : t * incidence H E ≤ 16*E.card*H.card := by nlinarith only [a]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ t^3 * incidence H E ^ 3 := Nat.mul_le_mul_right _ hm
    _ ≤ (16*E.card*H.card)^3 := by rw [← mul_pow]; exact Nat.pow_le_pow_left b _
    _ = _ := by ring

end Spectrum
end Orchard.RealRows.TheoremC
