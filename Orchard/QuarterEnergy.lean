import Orchard.QuarterCoset
import Mathlib.Combinatorics.Additive.Energy

/-!
# Two counts of the additive energy

Equal sums are partitioned by the completion label. Equal differences
are partitioned by the translation. Both use Mathlib's additive energy
on the retained set, including diagonal and repeated entries.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {B C H : Finset G} {M : ℕ}

private theorem card_equal_labels {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : Finset β) (f : α → β) (h : ∀ a ∈ S, f a ∈ T) :
    ((S ×ˢ S).filter fun a => f a.1 = f a.2).card =
      ∑ z ∈ T, ((S.filter fun a => f a = z).card)^2 := by
  let W := (S ×ˢ S).filter fun a => f a.1 = f a.2
  have ht : Set.MapsTo (fun a : α × α => f a.1) ↑W ↑T :=
    fun _ ha => h _ (mem_product.mp (mem_filter.mp ha).1).1
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro z _
  rw [sq, ← card_product]
  congr 1
  ext a
  simp only [W, mem_filter, mem_product]
  grind

/-- Ordered representations by a prescribed completion label. -/
def completionMultiplicity (κ : G) (B : Finset G) (z : G) : ℕ :=
  ((B ×ˢ B).filter fun a => κ - (a.1 + a.2) = z).card

theorem CompletionClosed.energy_by_completion (hc : CompletionClosed κ C) (hb : B ⊆ C) :
    B.addEnergy B = ∑ z ∈ C, (completionMultiplicity κ B z)^2 := by
  have h := card_equal_labels (B ×ˢ B) C (fun a => κ - (a.1 + a.2)) (by
    intro a ha
    obtain ⟨hx, hy⟩ := mem_product.mp ha
    exact hc _ (hb hx) _ (hb hy))
  rw [addEnergy_eq_card_filter]
  simpa only [sub_right_inj, completionMultiplicity] using h

/-- Ordered representations by a prescribed difference. -/
def differenceMultiplicity (B : Finset G) (g : G) : ℕ :=
  ((B ×ˢ B).filter fun a => a.1 - a.2 = g).card

theorem energy_by_difference (hd : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H) :
    B.addEnergy B = ∑ g ∈ H, (differenceMultiplicity B g)^2 := by
  have h := card_equal_labels (B ×ˢ B) H (fun a => a.1 - a.2)
    (fun _ ha => hd _ (mem_product.mp ha).1 _ (mem_product.mp ha).2)
  unfold differenceMultiplicity
  rw [← h, addEnergy]
  apply card_bij (fun a _ => (a.1, a.2.swap))
  · rintro ⟨⟨a, b⟩, c, d⟩ ha
    simp only [mem_filter, mem_product, Prod.swap_prod_mk, sub_eq_sub_iff_add_eq_add] at *
    grind [add_comm]
  · intro a _ b _ he
    rw [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Prod.swap_injective he.2)
  · rintro ⟨⟨a, b⟩, c, d⟩ ha
    refine ⟨((a, b), d, c), ?_, rfl⟩
    simp only [mem_filter, mem_product, sub_eq_sub_iff_add_eq_add] at *
    grind [add_comm]

theorem differenceMultiplicity_add_lostBy (B : Finset G) (g : G) :
    differenceMultiplicity B g + (lostBy B g).card = B.card := by
  have he : differenceMultiplicity B g = (B.filter fun x => x + g ∈ B).card := by
    symm
    apply card_bij (fun x _ => (x + g, x))
    · intro x hx
      obtain ⟨hx, hg⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hg, hx⟩, add_sub_cancel_left _ _⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
    · rintro ⟨x, y⟩ h
      obtain ⟨hp, he⟩ := mem_filter.mp h
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have hxy : y + g = x := by rw [← he, add_sub_cancel]
      exact ⟨y, mem_filter.mpr ⟨hy, hxy.symm ▸ hx⟩, Prod.ext hxy rfl⟩
  rw [he]
  exact card_filter_add_card_filter_not _

theorem sum_differenceMultiplicity (hd : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H) :
    ∑ g ∈ H, differenceMultiplicity B g = B.card * B.card := by
  have h : Set.MapsTo (fun a : G × G => a.1 - a.2) ↑(B ×ˢ B) ↑H :=
    fun _ ha => hd _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise h).symm

/-- A uniform loss bound on the difference labels bounds energy from above. -/
theorem energy_upper (hd : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H)
    (hl : ∀ g ∈ H, (lostBy B g).card ≤ M) :
    let u := (B.card : ℤ)
    (B.addEnergy B : ℤ) ≤ u*u*u - u*((H.card : ℤ)-u)*(u-M) := by
  intro u
  have hs : ∑ g ∈ H, (differenceMultiplicity B g : ℤ) = u*u := by
    rw [← Nat.cast_sum, sum_differenceMultiplicity hd, Nat.cast_mul]
  have hp (g : G) (hg : g ∈ H) :
      (differenceMultiplicity B g : ℤ)^2 ≤
        (2*u-M) * (differenceMultiplicity B g : ℤ) - u*(u-M) := by
    let a := (differenceMultiplicity B g : ℤ)
    have ha : u - a = ((lostBy B g).card : ℤ) := by
      have := differenceMultiplicity_add_lostBy B g
      unfold u a
      omega
    have hn := Int.mul_nonneg (show 0 ≤ u - a by omega)
      (show 0 ≤ a - (u-M) by have := hl g hg; omega)
    rw [show (u-a)*(a-(u-M)) = (2*u-M)*a - u*(u-M) - a^2 by ring] at hn
    exact sub_nonneg.mp hn
  have h := sum_le_sum hp
  rw [sum_sub_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul] at h
  rw [energy_by_difference hd, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact h.trans_eq (by ring)

/-- Cauchy-Schwarz on retained labels and holes separately, including zero holes. -/
theorem CompletionClosed.energy_lower (hc : CompletionClosed κ C) (hb : B ⊆ C) :
    let u := (B.card : ℤ)
    let r := ((C \ B).card : ℤ)
    let d := ((missingPairs κ B).card : ℤ)
    r*(u*u-d)*(u*u-d) + u*d*d ≤ u*r*(B.addEnergy B : ℤ) := by
  let f := completionMultiplicity κ B
  let R := C \ B
  have h₁ : ∑ z ∈ R, f z = (missingPairs κ B).card := by
    unfold f completionMultiplicity
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext a
    simp only [R, missingPairs, mem_filter, mem_sdiff]
    exact ⟨fun ⟨ha, _, hn⟩ => ⟨ha, hn⟩,
      fun ⟨ha, hn⟩ => ⟨ha, hc _ (hb (mem_product.mp ha).1) _ (hb (mem_product.mp ha).2), hn⟩⟩
  have h₂ : (∑ z ∈ B, f z) + (missingPairs κ B).card = B.card * B.card := by
    unfold f completionMultiplicity
    rw [sum_card_fiberwise_eq_card_filter, ← card_product]
    exact card_filter_add_card_filter_not _
  have h₃ : (∑ z ∈ B, (f z)^2) + (∑ z ∈ R, (f z)^2) = B.addEnergy B := by
    rw [hc.energy_by_completion hb, add_comm]
    exact sum_sdiff hb
  have hsq (X : Finset G) :
      (∑ z ∈ X, f z)^2 ≤ X.card * ∑ z ∈ X, (f z)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) X 1 f
  have h : R.card * (∑ z ∈ B, f z)^2 + B.card * (∑ z ∈ R, f z)^2 ≤
      B.card * R.card * B.addEnergy B := by
    rw [← h₃]
    exact (Nat.add_le_add (Nat.mul_le_mul_left R.card (hsq B))
      (Nat.mul_le_mul_left B.card (hsq R))).trans_eq (by ring)
  rw [h₁] at h
  have hb' : ((∑ z ∈ B, f z : ℕ) : ℤ) =
      (B.card : ℤ) * B.card - (missingPairs κ B).card := by omega
  have hi := Int.ofNat_le.mpr h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hb', Nat.cast_mul, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_mul] at hi
  dsimp only
  simp only [sq, mul_assoc] at hi ⊢
  exact hi

end Orchard

#print axioms Orchard.CompletionClosed.energy_by_completion
#print axioms Orchard.energy_by_difference
#print axioms Orchard.energy_upper
#print axioms Orchard.CompletionClosed.energy_lower
