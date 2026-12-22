import research.translation.SecondUpper

/-! Exact simultaneous deletion, with separate costs for internal tangents
and internal triples. All counts here concern labels before the deletion. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A B R : Finset G} {κ : G}

theorem sum_fibres (κ : G) (B R : Finset G) :
    ∑ h ∈ R, (fibre κ B h).card = (B.filter fun x => κ - (x+x) ∈ R).card := by
  let f := fun x : G => κ - (x+x)
  rw [card_eq_sum_card_fiberwise (f := f) (s := B.filter fun x => κ - (x+x) ∈ R) (t := R) (fun x hx => (mem_filter.mp hx).2)]
  refine sum_congr rfl fun h hh => ?_
  congr 1
  ext x
  simp only [fibre,mem_filter,f]
  grind

theorem erase_many (hc : CompletionClosed κ B) (hs : A ⊆ B) (hr : B \ A = R) :
    (completionPairs κ A).card + (R.card+3)*A.card +
      6*((tangentPoints κ R).card + (completionTriples κ R).card) =
      A.card*A.card + R.card*R.card + 2*(flexes κ B).card +
        3*(∑ h ∈ R, (fibre κ B h).card) := by
  have hsplit (p : G → Prop) [DecidablePred p] :
      (R.filter p).card + (A.filter p).card = (B.filter p).card := by
    have he : R.filter p = B.filter p \ A.filter p := by
      ext x
      simp only [← hr,mem_filter,mem_sdiff]
      tauto
    rw [he]
    exact card_sdiff_add_card_eq_card (filter_subset_filter p hs)
  have hf : (flexes κ R).card + (flexes κ A).card = (flexes κ B).card :=
    hsplit (fun x => (3:ℕ) • x = κ)
  have ht := hsplit (fun x => κ - (x+x) ∈ R)
  have ht' : (A.filter fun x => κ - (x+x) ∈ R) = A \ tangentPoints κ A := by
    ext x
    by_cases hx : x ∈ A
    · simp [← hr,tangentPoints,hx,hc x (hs hx) x (hs hx)]
    simp [tangentPoints,hx]
  rw [ht',← sum_fibres κ B R] at ht
  change (tangentPoints κ R).card + _ = _ at ht
  have hp := hc.complementary hs
  rw [hr,mul_comm A.card R.card] at hp
  have ha := card_missingPairs_identity κ A
  have hb := card_missingPairs_identity κ R
  rw [card_completionPairs_eq_six] at hb
  have := card_sdiff_add_card_eq_card (show tangentPoints κ A ⊆ A from filter_subset _ _)
  rw [add_mul]
  omega

def manyBonus (n r : ℕ) := r*r + 2*Nat.gcd 3 (n+r) + 3*(r*Nat.gcd 4 (n+r))

theorem many_upper (hc : CompletionClosed κ B) (hs : A ⊆ B) (hr : B \ A = R)
    (h₂ : ∀ t : G, (B.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : (flexes κ B).card ≤ 3) :
    (completionPairs κ A).card + (R.card+3)*A.card ≤
      A.card*A.card + manyBonus A.card R.card := by
  have hv : ∑ h ∈ R, (fibre κ B h).card ≤ R.card * Nat.gcd 4 B.card := by
    simpa using sum_le_sum (s := R) (fun h _ => fibre_bound hc h₂ h)
  have hf := hc.card_flexes_le_gcd h₃
  have ht := erase_many hc hs hr
  have hs' := card_sdiff_add_card_eq_card hs
  rw [hr,add_comm] at hs'
  rw [manyBonus,hs']
  omega

#print axioms erase_many
#print axioms many_upper
end Orchard.RealRows.Second
