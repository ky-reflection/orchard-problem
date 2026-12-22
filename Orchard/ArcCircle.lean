import Orchard.ArcContact

/-!
# A closed orbit and the disjoint interval through its mate

When both contacts are on the same string, the two arms form a
complete orbit. A reciprocal strip continues a second interval
outside it. Either this interval accounts for a second full orbit,
or its length is bounded by the remaining labels.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {n m x y a i A : ℕ}

theorem FreeStep.extend (h : FreeStep δ m) (hn : n < 2*m) (he : n • δ = 0) :
    FreeStep δ n := by
  intro i hi hj hz
  by_cases hu : i < m
  · exact h i hi hu hz
  apply h (n-i) (by omega) (by omega)
  have hs := add_smul (n-i) i δ
  rw [Nat.sub_add_cancel hj.le,he,hz,add_zero] at hs
  exact hs.symm

theorem Arm.period (hx : Arm X P Q δ x) (hy : Arm X P Q (-δ) y) :
    (x+y) • δ = 0 := by
  have he := add_left_cancel (hx.ends.trans hy.ends.symm)
  rw [add_smul,he,smul_neg,neg_add_cancel]

theorem Arm.fold (hx : Arm X P Q δ x) (hy : Arm X P Q (-δ) y)
    {U : G → Prop} (h₁ : ∀ t ≤ x, U (P+t • δ)) (h₂ : ∀ t ≤ y, U (P+t • (-δ))) :
    ∀ t < x+y, U (P+t • δ) := by
  intro t ht
  by_cases hl : t ≤ x
  · exact h₁ t hl
  have he : t • δ = (x+y-t) • (-δ) := by
    rw [smul_neg,eq_neg_iff_add_eq_zero,← add_smul,Nat.add_sub_of_le ht.le,hx.period hy]
  rw [he]
  exact h₂ _ (by omega)

structure Circuit (X : Finset G) (P R δ : G) (n : ℕ) : Prop where
  pos : 0 < n
  free : FreeStep δ n
  period : n • δ = 0
  inside : ∀ t < n, P+t • δ ∈ X
  avoids : ∀ t < n, P+t • δ ≠ R

theorem Arm.circuit (hx : Arm X P Q δ x) (hy : Arm X P Q (-δ) y)
    (h₁ : ∀ t ≤ x, P+t • δ ≠ R) (h₂ : ∀ t ≤ y, P+t • (-δ) ≠ R)
    (hf : FreeStep δ m) (hm : x+y < 2*m) (hp : 0 < x+y) :
    Circuit X P R δ (x+y) :=
  ⟨hp,hf.extend hm (hx.period hy),hx.period hy,
    hx.fold hy (U := fun z => z ∈ X) hx.inside hy.inside,
    hx.fold hy (U := fun z => z ≠ R) h₁ h₂⟩

namespace Circuit

variable (h : Circuit X P R δ n)
include h

theorem avoids_all (t : ℕ) : P+t • δ ≠ R := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < n
    · exact h.avoids t ht
    have hp := h.pos
    have he := ih (t-n) (by omega)
    rwa [show t • δ = (t-n) • δ from by
      conv_lhs => rw [← Nat.sub_add_cancel (le_of_not_gt ht),add_smul,h.period,add_zero]]

theorem neg : Circuit X P R (-δ) n := by
  refine ⟨h.pos,h.free.neg,by rw [smul_neg,h.period,neg_zero],?_,?_⟩
  all_goals
    intro t ht
    by_cases hz : t = 0
    · subst t
      rw [zero_smul]
      first | simpa only [zero_smul] using h.inside 0 h.pos
            | simpa only [zero_smul] using h.avoids 0 h.pos
    have he : t • (-δ) = (n-t) • δ := by
      rw [smul_neg,neg_eq_iff_add_eq_zero,← add_smul,Nat.add_sub_of_le ht.le,h.period]
    rw [he]
    first | exact h.inside _ (by omega) | exact h.avoids _ (by omega)

theorem interval (ha : ∀ t ≤ a, R - t • δ ∈ X) (hi : ∀ t ≤ i, R + t • δ ∈ X) :
    n + min n (a+i+1) ≤ X.card := by
  let m := min n (a+i+1)
  let f := fun t : ℕ => P + t • δ
  let g := fun t : ℕ => R - a • δ + t • δ
  have hi' (t : ℕ) (ht : t < m) : g t ∈ X := by
    have ht' : t < a+i+1 := ht.trans_le (min_le_right _ _)
    by_cases hu : t ≤ a
    · have he : g t = R - (a-t) • δ := by
        unfold g
        conv_lhs => rw [show a=(a-t)+t by omega,add_smul]
        abel
      rw [he]
      exact ha _ (by omega)
    have he : g t = R + (t-a) • δ := by
      unfold g
      conv_lhs => rw [← Nat.add_sub_of_le (by omega : a ≤ t),add_smul]
      abel
    rw [he]
    exact hi _ (by omega)
  have hd : Disjoint ((range n).image f) ((range m).image g) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,he⟩ := mem_image.mp hz'
    have hs' : s < n := (mem_range.mp hs).trans_le (min_le_left _ _)
    apply h.avoids_all (t+a+(n-s))
    rw [add_smul,add_smul,← add_assoc,← add_assoc,← show g s = P+t • δ from he]
    unfold g
    have hv := add_smul s (n-s) δ
    rw [Nat.add_sub_of_le hs'.le,h.period] at hv
    rw [show R-a • δ+s • δ+a • δ+(n-s) • δ = R+(s • δ+(n-s) • δ) by abel,← hv,add_zero]
  have hu : (range n).image f ∪ (range m).image g ⊆ X := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact h.inside _ (mem_range.mp ht)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact hi' _ (mem_range.mp ht)
  have hc := card_le_card hu
  have hf : Set.InjOn f ↑(range n) := h.free.inj P
  have hg : Set.InjOn g ↑(range m) := (h.free.sub (min_le_left _ _)).inj _
  rwa [card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn hg,card_range,
    card_range] at hc

end Circuit
end Orchard.RealRows

#print axioms Orchard.RealRows.Arm.circuit
#print axioms Orchard.RealRows.Circuit.interval
