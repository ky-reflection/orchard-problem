import Orchard.SmallTranslation
import triples.orchard_fibre
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Angular budgets and low-loss rows at sizes 75 to 89

The row relation records internal defects. The degree function counts
all defects in the ambient configuration, so it has fixed parity.
A matching bound pays for uncharged off-diagonal failures.
-/

namespace Orchard

open Finset OrchardFibre

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def offFailures (κ : G) (A : Finset G) (D : Finset (G × G)) :=
  (missingPairs κ A).filter fun x => x.1 ≠ x.2 ∧ x ∉ D

def defectRow (D : Finset (G × G)) (x : G) := D.filter fun a => a.1 = x

def arcPivots (w : Frame) (κ : G) (A : Finset G) :=
  A.filter fun x => ((missingRow κ A x).card : ℤ) ≤ w.b

/-- The finite data needed before considering the generated coset.
The off-diagonal row bound omits the diagonal place. -/
structure ArcBudget (w : Frame) (κ : G) (A : Finset G) (k : ℕ) (D : Finset (G × G))
    (degree : G → ℤ) : Prop where
  smooth : SmoothBudget κ A k D
  size : (A.card : ℤ) = w.m
  exterior : (k : ℤ) = w.k
  parity : ∀ x ∈ A, degree x % 2 = w.ep
  internal : ∀ x ∈ A, ((defectRow D x).card : ℤ) ≤ degree x
  total : ∑ x ∈ A, degree x ≤ w.G
  row : ∀ x ∈ A, (defectRow (offFailures κ A D) x).card ≤ k
  matching : ((offFailures κ A D).card : ℤ) ≤ w.k * (w.m - w.m % 2)

variable {w : Frame} {κ : G} {A X Y : Finset G} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcBudget

theorem defects (h : ArcBudget w κ A k D degree) : (D.card : ℤ) ≤ w.G := by
  have hm : (↑D : Set (G × G)).MapsTo Prod.fst ↑A :=
    fun _ ha => (mem_offDiag.mp (h.smooth.subset ha)).1
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum h.internal).trans h.total

theorem failures (h : ArcBudget w κ A k D degree) :
    ((missingPairs κ A).card : ℤ) ≤ w.D := by
  have hs : missingPairs κ A ⊆ D ∪ offFailures κ A D ∪ A.diag := by
    intro a ha
    by_cases hd : a ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
    by_cases he : a.1 = a.2
    · exact mem_union.mpr (.inr (mem_diag.mpr ⟨(mem_missingPairs.mp ha).1, he⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨ha, he, hd⟩))))
  have h₁ := (card_le_card hs).trans (card_union_le _ _)
  have h₂ := card_union_le D (offFailures κ A D)
  rw [diag_card] at h₁
  have h₃ := h.defects
  have h₄ := h.matching
  have h₅ := h.size
  unfold Frame.D Frame.c
  linarith

theorem row_bound (h : ArcBudget w κ A k D degree) {x : G} (hx : x ∈ A) :
    ((missingRow κ A x).card : ℤ) ≤ w.c + degree x := by
  let U := (missingRow κ A x).filter fun y => (x, y) ∉ D
  have hs : missingRow κ A x ⊆ (defectRow D x).image Prod.snd ∪ U := by
    intro y hy
    by_cases hd : (x,y) ∈ D
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨hd, rfl⟩, rfl⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy, hd⟩))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have hi : ((defectRow D x).image Prod.snd).card ≤ (defectRow D x).card := card_image_le
  have hu : U.card ≤ k + 1 := h.smooth.row x hx
  have hk := h.exterior
  have hr := h.internal x hx
  unfold Frame.c
  omega

theorem rounded (h : ArcBudget w κ A k D degree) {x : G} (hx : x ∈ A)
    {d : ℤ} (hd : d ≤ degree x) : w.parity d ≤ degree x := by
  have := h.parity x hx
  unfold Frame.parity
  omega

theorem mandatory (h : ArcBudget w κ A k D degree) {x : G} (hx : x ∈ A) : w.ep ≤ degree x := by
  have := h.parity x hx
  have := h.internal x hx
  omega

theorem sum_lower (h : ArcBudget w κ A k D degree) (hx : X ⊆ A) {d : ℤ}
    (hd : ∀ x ∈ X, d ≤ degree x) :
    (X.card : ℤ) * w.parity d + (w.m - X.card) * w.ep ≤ w.G := by
  have ht := sum_le_sum (s := X) fun x hm => h.rounded (hx hm) (hd _ hm)
  have hu := sum_le_sum (s := A \ X) fun x hm => h.mandatory (mem_sdiff.mp hm).1
  have hs := add_le_add hu ht
  rw [sum_sdiff hx, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset hx, Nat.cast_sub (card_le_card hx), h.size] at hs
  rw [add_comm]
  exact hs.trans h.total

theorem omitted (h : ArcBudget w κ A k D degree) (hw : w.Ready) :
    ((A \ arcPivots w κ A).card : ℤ) ≤ w.sMax := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := hw
  apply hc
  apply h.sum_lower (d := w.d) sdiff_subset
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have hl : w.b < ((missingRow κ A x).card : ℤ) := lt_of_not_ge fun he =>
    hn (mem_filter.mpr ⟨hx, he⟩)
  have := h.row_bound hx
  unfold Frame.d
  omega

theorem pivot_exists (h : ArcBudget w κ A k D degree) (hw : w.Ready) :
    (arcPivots w κ A).Nonempty := by
  have hc := card_sdiff_add_card_eq_card (show arcPivots w κ A ⊆ A from filter_subset _ _)
  have := h.omitted hw
  have := h.size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hw
  exact card_pos.mp (by omega)

theorem gap (h : ArcBudget w κ A k D degree) (hw : w.Ready) (g : G) :
    ((lostBy A g).card : ℤ) ≤ w.M ∨ w.H ≤ (lostBy A g).card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hg, _⟩ := hw
  apply hg
  have ht := (h.smooth.translation_defect_le g).trans h.defects
  rw [h.size, h.exterior] at ht
  unfold Frame.c
  linarith only [ht]

end ArcBudget
end Orchard

#print axioms Orchard.ArcBudget.defects
#print axioms Orchard.ArcBudget.failures
#print axioms Orchard.ArcBudget.row_bound
#print axioms Orchard.ArcBudget.omitted
#print axioms Orchard.ArcBudget.pivot_exists
#print axioms Orchard.ArcBudget.gap
