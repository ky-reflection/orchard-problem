import research.translation.CPrune
import research.translation.VerticalSteps

/-! First-stage conditional interface. Statement itself has no parameters.
The four missing proofs are hypotheses of conditional_C, not instances. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

variable {S : Finset Point}

def Coordinated (S : Finset Point) (x y z : Point) :=
  ∃ (w : Sync.View S x y z) (v : Sync.View S y z x) (k : Sync.View S z x y),
    Long S w.d.m ∧ Long S v.d.m ∧ Long S k.d.m ∧
    ∃ a b c, Sync.Frame S x y z a b c ∧ Sync.Aligned w a b c ∧ Sync.Aligned v b c a ∧
      Sync.Aligned k c a b ∧
      ∀ l m n, Sync.Frame S x y z l m n → l = a ∧ m = b ∧ n = c

theorem coordinate {c : ArrangementRuns S} (hc : Input S c) (hs : ShortSupports S)
    (x y z : Point) (h : Clean S x y z) : Coordinated S x y z := by
  have rot (a b c) (e : Clean S a b c) : Clean S b c a :=
    (clean_linear S ((clean_linear S e).2.1)).2.2
  obtain ⟨w,hw⟩ := view hs h
  obtain ⟨v,hv⟩ := view hs (rot _ _ _ h)
  obtain ⟨k,hk⟩ := view hs (rot _ _ _ (rot _ _ _ h))
  exact ⟨w,v,k,hw,hv,hk,Sync.synchronize hc.spans w v k⟩

/-- A linear change of homogeneous coordinates, restricted to the
original affine plane. Rows a,b,c act on (x,y,1). -/
def form (a : Homogeneous) (p : Point) := a.x*p.1 + a.y*p.2 + a.z

def Lattice (S : Finset Point) (K M : ℕ) :=
  ∃ (a b c : Homogeneous) (U : Finset Point), Homogeneous.det a b c ≠ 0 ∧
    U ⊆ S ∧ M ≤ U.card ∧ ∀ p ∈ U, form c p ≠ 0 ∧
    ∃ i j : ℕ, i < K ∧ j < K ∧ form a p = (i:ℝ)*form c p ∧ form b p = (j:ℝ)*form c p

/-- Rows and columns are indexed by naturals. For each intersecting
row/column, their neighbourhoods are supported on two arithmetic strings.
Only their actual intersections need to lie on the lattice. -/
def Overlap (S : Finset Point) :=
  ∃ (A B : Finset ℕ) (E : ℕ → ℕ → Prop) (P K : ℕ),
    A.card ≤ P ∧ B.card ≤ P ∧ 0 < Grid.mass A B E ∧ K^5000 ≤ S.card^2502 ∧
    S.card^9745 * (P^6)^10000 ≤ (Grid.mass A B E ^ 4)^10000 ∧
    ∀ a ∈ A, ∀ b ∈ B, E a b →
      Lattice S K (Grid.mass (A.filter fun x => E x b) (B.filter (E a)) E)

def BigGrid (S : Finset Point) :=
  ∃ K M : ℕ, K^5000 ≤ S.card^2502 ∧ S.card^9745 ≤ M^10000 ∧ Lattice S K M

theorem big_grid (h : Overlap S) : BigGrid S := by
  obtain ⟨A,B,E,P,K,ha,hb,hz,hk,hl,hg⟩ := h
  obtain ⟨a,ha',b,hb',e,h⟩ := Grid.extract A B E ha hb hz
  have pos : 0 < P := (card_pos.mpr ⟨a,ha'⟩).trans_le ha
  refine ⟨K,_,hk,?_,hg a ha' b hb' e⟩
  have hu := hl.trans (Nat.pow_le_pow_left h 10000)
  rw [mul_pow, Nat.mul_comm _ ((P^6)^10000)] at hu
  exact Nat.le_of_mul_le_mul_left hu (pow_pos (pow_pos pos _) _)

/-- All remaining losses are measured in ordered pairs of the original S. -/
def PencilConclusion (S : Finset Point) (T : Triples) :=
  Overlap S ∨ ∃ U : Triples, linearTriple S U ∧ (∀ x y z, U x y z → T x y z) ∧
    100000 * uncovered S U ≤ 100000 * uncovered S T + S.card^2 ∧ Vertical S U

def EventuallyOn (P : ∀ (S : Finset Point), ArrangementRuns S → Prop) :=
  ∃ N : ℕ, ∀ (S : Finset Point) (c : ArrangementRuns S),
    N ≤ S.card → InRange S → Input S c → ¬ Large S → P S c

def ConicGoal := EventuallyOn (fun S _ => SmallConics S)
def IncidenceGoal := EventuallyOn (fun S _ =>
  2000000 * Grid.mass S S (RichPair S) ≤ S.card^2)
def PencilGoal := EventuallyOn (fun S _ =>
  ∀ T : Triples, linearTriple S T → 200000 * uncovered S T ≤ S.card^2 →
    (∀ x y z, T x y z → Coordinated S x y z) → PencilConclusion S T)
def GridGoal := EventuallyOn (fun S _ => ¬ BigGrid S)

def trimThreshold : ℕ := 1000000000^10000

theorem trimmed {c : ArrangementRuns S} (hc : Input S c)
    (hn : 2 ≤ S.card) (ht : trimThreshold ≤ S.card) (hd : InRange S)
    (hi : 2000000 * Grid.mass S S (RichPair S) ≤ S.card^2) :
    200000 * uncovered S (Clean S) ≤ S.card^2 := by
  obtain ⟨k,hk,he,hmax⟩ := cutoff hn
  have hm := short_cost hk hmax hc
  have hl := scale (M := 1000000000) ht he hd
  have hh := split_loss S
  nlinarith only [hm,hl,hh,hi,Nat.zero_le (k*defects S)]

/-- This theorem is conditional. Each argument names a remaining proof. -/
theorem conditional_C (conics : ConicGoal) (incidences : IncidenceGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement := by
  obtain ⟨n₁,h₁⟩ := conics
  obtain ⟨n₂,h₂⟩ := incidences
  obtain ⟨n₃,h₃⟩ := pencils
  obtain ⟨n₄,h₄⟩ := grids
  refine ⟨n₁+n₂+n₃+n₄+60000^3+trimThreshold,?_⟩
  intro S hn hd
  have hn' : 60000^3 ≤ S.card := by omega
  have hs := size hn' hd
  have hb : 1 ≤ budget S := le_max_left _ _
  obtain ⟨c,hc⟩ := input hb ((ceiling (by omega) hb).mp le_rfl) hs
  apply recover hc hs
  by_contra h
  have ht := small hc (by omega) h (h₁ S c (by omega) hd hc h)
  have hu := trimmed hc (by omega) (by omega) hd (h₂ S c (by omega) hd hc h)
  rcases h₃ S c (by omega) hd hc h (Clean S) (clean_linear S) hu (coordinate hc ht) with ho|hv
  · exact h₄ S c (by omega) hd hc h (big_grid ho)
  obtain ⟨U,hl,_,he,hv⟩ := hv
  have gap := vector_gap hl (by omega) (vertical_vectors hl hv)
  omega

#print axioms conditional_C
end Orchard.RealRows.TheoremC
