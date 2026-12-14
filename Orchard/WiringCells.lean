import Orchard.WiringRelabel
import Mathlib.Data.Finset.Sort

/-!
# A finite ordered support for both sectors

Coordinates can be replaced by row and column indices. The transformed
cells retain exactly the two strict axis orders, including their ties.
No preservation of slopes or collinearity under this replacement is
required. The two reversal sequences are transported instead.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

abbrev Cell (m : ℕ) := Fin m × Fin m

variable {m r : ℕ} {U : Finset (Cell m)} {S T : Finset Point} {p q c : Point}
  {X Y : Point → ℝ} {f : Cell m → Point}

def cellX (a : Cell m) : ℝ := a.1.val
def cellY (a : Cell m) : ℝ := a.2.val

structure Paired (U : Finset (Cell m)) : Prop where
  size : U.card = 2*m
  rows : ∀ i : Fin m, (U.filter fun a => a.1 = i).card = 2
  columns : ∀ j : Fin m, (U.filter fun a => a.2 = j).card = 2

def Candidate (m r : ℕ) : Prop :=
  ∃ U : Finset (Cell m), Paired U ∧ TwoRuns U cellX cellY r

structure Ranking (U : Finset (Cell m)) (T : Finset Point) (f : Cell m → Point)
    (X Y : Point → ℝ) (A B : Fin m ↪o ℝ) : Prop extends Relabel U T f where
  first : ∀ a ∈ U, X (f a) = A a.1
  second : ∀ a ∈ U, Y (f a) = B a.2

variable {A B : Fin m ↪o ℝ}

theorem exists_ranking (hx : (T.image X).card = m) (hy : (T.image Y).card = m)
    (hi : ∀ a ∈ T, ∀ b ∈ T, X a = X b → Y a = Y b → a = b) :
    ∃ U : Finset (Cell m), ∃ f : Cell m → Point,
      Ranking U T f X Y ((T.image X).orderEmbOfFin hx) ((T.image Y).orderEmbOfFin hy) := by
  let A := (T.image X).orderEmbOfFin hx
  let B := (T.image Y).orderEmbOfFin hy
  let P (a : Cell m) := ∃ p ∈ T, X p = A a.1 ∧ Y p = B a.2
  let U := univ.filter P
  let f (a : Cell m) := if ha : P a then Classical.choose ha else ((0,0) : Point)
  have hf (a : Cell m) (ha : a ∈ U) : f a ∈ T ∧ X (f a) = A a.1 ∧ Y (f a) = B a.2 := by
    have he := (mem_filter.mp ha).2
    dsimp only [f]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  refine ⟨U,f,⟨fun a ha => (hf a ha).1,?_,?_⟩,fun a ha => (hf a ha).2.1,fun a ha => (hf a ha).2.2⟩
  · intro a ha b hb he
    obtain ⟨_,h₁,h₂⟩ := hf a ha
    rw [he,(hf b hb).2.1] at h₁
    rw [he,(hf b hb).2.2] at h₂
    exact Prod.ext (A.injective h₁.symm) (B.injective h₂.symm)
  intro p hp
  have hx' : X p ∈ Set.range A := by
    rw [show Set.range A = (↑(T.image X) : Set ℝ) from range_orderEmbOfFin _ hx]
    exact mem_image_of_mem _ hp
  have hy' : Y p ∈ Set.range B := by
    rw [show Set.range B = (↑(T.image Y) : Set ℝ) from range_orderEmbOfFin _ hy]
    exact mem_image_of_mem _ hp
  obtain ⟨i,h₁⟩ := hx'
  obtain ⟨j,h₂⟩ := hy'
  have ha : (i,j) ∈ U := mem_filter.mpr ⟨mem_univ _,p,hp,h₁.symm,h₂.symm⟩
  obtain ⟨hp',he,hf'⟩ := hf _ ha
  exact ⟨(i,j),ha,hi _ hp' _ hp (he.trans h₁) (hf'.trans h₂)⟩

namespace Ranking
variable (h : Ranking U T f X Y A B)
include h

theorem axisX : Axis U f X cellX := by
  intro a ha b hb
  rw [h.first _ ha,h.first _ hb,A.lt_iff_lt]
  exact Nat.cast_lt

theorem axisY : Axis U f Y cellY := by
  intro a ha b hb
  rw [h.second _ ha,h.second _ hb,B.lt_iff_lt]
  exact Nat.cast_lt

theorem paired (hs : T.card = 2*m) (hx : Doubled T X) (hy : Doubled T Y)
    (h₁ : ∀ i, A i ∈ T.image X) (h₂ : ∀ j, B j ∈ T.image Y) : Paired U := by
  refine ⟨h.card.trans hs,?_,?_⟩
  · intro i
    obtain ⟨p,hp,he⟩ := mem_image.mp (h₁ i)
    rw [← hx p hp]
    apply h.filter_card
    intro a ha
    rw [h.first _ ha,he,A.injective.eq_iff]
  intro j
  obtain ⟨p,hp,he⟩ := mem_image.mp (h₂ j)
  rw [← hy p hp]
  apply h.filter_card
  intro a ha
  rw [h.second _ ha,he,B.injective.eq_iff]

end Ranking

theorem LeafGrid.candidate (g : LeafGrid S p q c m)
    (hr : TwoRuns (off S p q) (coord p q c) (coord q p c) r) : Candidate m r := by
  obtain ⟨U,f,h⟩ := exists_ranking g.row_count g.column_count
    (fun _ ha _ hb hx hy => g.distinct ha hb (Prod.ext hx hy))
  exact ⟨U,h.paired g.size g.rows g.columns (orderEmbOfFin_mem _ g.row_count)
      (orderEmbOfFin_mem _ g.column_count),h.two_runs h.axisX h.axisY hr⟩

end Orchard.Wiring

namespace Orchard.Small
open Wiring
variable {S : Finset Point}

theorem candidate_18 (hn : S.card = 18) (ht : 47 ≤ triples S) : Candidate 8 31 := by
  obtain ⟨_,_,_,g,hr⟩ := two_runs_18 hn ht
  exact g.candidate hr

theorem candidate_20 (hn : S.card = 20) (ht : 59 ≤ triples S) : Candidate 9 41 := by
  obtain ⟨_,_,_,g,hr⟩ := two_runs_20 hn ht
  exact g.candidate hr

theorem upper_18_of_no_candidate (hn : S.card = 18) (hc : ¬ Candidate 8 31) :
    triples S ≤ 46 :=
  Nat.le_of_lt_succ (lt_of_not_ge (mt (candidate_18 hn) hc))

end Orchard.Small

#print axioms Orchard.Wiring.exists_ranking
#print axioms Orchard.Wiring.LeafGrid.candidate
#print axioms Orchard.Small.candidate_18
#print axioms Orchard.Small.candidate_20
#print axioms Orchard.Small.upper_18_of_no_candidate
