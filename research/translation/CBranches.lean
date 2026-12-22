import research.translation.COrders
import Orchard.WiringEnumeration

/-! Replace the incidence estimate by a uniform branch-order statement.
Only sampled heights matter. Ties are resolved by the fixed track index. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Orchard.Wiring (Before rank rank_lt Separates)

structure Branches (S : Finset Point) (F : Finset (Finset Point)) where
  tracks : Finset ℕ
  count : tracks.card ≤ 1000 * F.card
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  point : ℕ → Point
  inj : Set.InjOn point ↑(range S.card)
  height : ℕ → ℕ → ℝ
  level : ℕ → ℝ
  sound : ∀ t < S.card, ∀ c ∈ tracks, height t c = level t → point t ∈ label c
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < S.card, point t = p ∧ height t c = level t
  crossings : ∀ c ∈ tracks, ∀ d ∈ tracks, ∀ n : ℕ, ((range n).filter fun i =>
    ¬ (Before (height i) Nat.cast d c ↔ Before (height (i+1)) Nat.cast d c)).card ≤ 1000

namespace Branches
variable {S : Finset Point} {F : Finset (Finset Point)} (w : Branches S F)

def idx (t c : ℕ) := rank w.tracks (w.height t) Nat.cast c
def key (t c : ℕ) : ℝ := 2 * (w.idx t c : ℝ) + 1
def low (t : ℕ) := (w.tracks.filter fun c => w.height t c < w.level t).card
def high (t : ℕ) := (w.tracks.filter fun c => w.height t c ≤ w.level t).card

theorem sep (t : ℕ) : Separates w.tracks (w.height t) Nat.cast :=
  fun _ _ _ _ _ he => Nat.cast_injective he

theorem lt_key (t c d : ℕ) (hc : c ∈ w.tracks) (hd : d ∈ w.tracks) :
    w.key t c < w.key t d ↔ Before (w.height t) Nat.cast c d := by
  have h (x y : ℕ) (hx : x ∈ w.tracks) (e : Before (w.height t) Nat.cast x y) :
      w.key t x < w.key t y := by
    have a : (w.idx t x : ℝ) < w.idx t y := by exact_mod_cast rank_lt hx e
    unfold key
    linarith
  refine ⟨fun e => ?_,h _ _ hc⟩
  rcases (w.sep t).cases hc hd with rfl|a|b
  · exact False.elim ((lt_irrefl _) e)
  · exact a
  exact False.elim ((h _ _ hd b).not_ge e.le)

theorem interval (t c : ℕ) (hc : c ∈ w.tracks) :
    2*(w.low t:ℝ) ≤ w.key t c ∧ w.key t c ≤ 2*(w.high t:ℝ) ↔ w.height t c = w.level t := by
  have left (h : w.height t c < w.level t) : w.idx t c < w.low t := by
    apply card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,(he.elim le_of_lt (fun e => e.1.le)).trans_lt h⟩
    · have := (mem_filter.mp (sub (mem_filter.mpr ⟨hc,h⟩))).2
      simp [Before] at this
  have right (h : w.level t < w.height t c) : w.high t ≤ w.idx t c := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,.inl (he.trans_lt h)⟩
  have lo (e : w.height t c = w.level t) : w.low t ≤ w.idx t c := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,.inl (he.trans_eq e.symm)⟩
  have hi (e : w.height t c = w.level t) : w.idx t c < w.high t := by
    apply card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,(he.elim le_of_lt (fun a => a.1.le)).trans_eq e⟩
    · have := (mem_filter.mp (sub (mem_filter.mpr ⟨hc,e.le⟩))).2
      simp [Before] at this
  unfold key
  have casts (a b : ℕ) (e : a < b) : (a:ℝ)+1 ≤ b := by exact_mod_cast e
  constructor
  · intro h
    rcases lt_trichotomy (w.height t c) (w.level t) with a|a|a
    · linarith [casts _ _ (left a)]
    · exact a
    have h' : (w.high t : ℝ) ≤ w.idx t c := by exact_mod_cast right a
    linarith
  · intro e
    have h' : (w.low t : ℝ) ≤ w.idx t c := by exact_mod_cast lo e
    constructor <;> linarith [casts _ _ (hi e)]

def orders {q : ℕ} (hq : 1000 ≤ q) (hs : S.card ≤ q^1001) (hf : F.card = q^990)
    (hh : ∀ X ∈ F, X.card ≤ q^503) : Orders F q := by
  have count := w.count
  rw [hf] at count
  refine ⟨w.tracks,count,w.label,w.valid,S.card,hs,w.point,w.key,?_,?_,
    fun t => 2*(w.low t : ℝ),fun t => 2*(w.high t : ℝ),?_,?_⟩
  · intro t c hc d hd e
    rcases (w.sep t).cases hc hd with a|a|a
    · exact a
    · exact False.elim (((w.lt_key t c d hc hd).mpr a).ne e)
    exact False.elim (((w.lt_key t d c hd hc).mpr a).ne e.symm)
  · intro c hc d hd t
    unfold changes
    simp_rw [w.lt_key _ d c hd hc]
    exact w.crossings c hc d hd t
  · let E := fun t c => 2*(w.low t : ℝ) ≤ w.key t c ∧ w.key t c ≤ 2*(w.high t : ℝ)
    have row (c) (hc : c ∈ w.tracks) :
        ((range S.card).filter fun t => E t c).card ≤ q^503 := by
      apply le_trans _ (hh _ (w.valid _ hc))
      apply card_le_card_of_injOn w.point
      · intro t ht
        obtain ⟨ht,he⟩ := mem_filter.mp ht
        exact w.sound t (mem_range.mp ht) c hc ((w.interval t c hc).mp he)
      exact w.inj.mono (filter_subset _ _)
    have hle := sum_le_card_nsmul _ _ _ row
    simp only [card_filter] at hle ⊢
    rw [sum_comm,smul_eq_mul] at hle
    have mul := Nat.mul_le_mul_right (q^503) count
    rw [mul_assoc,← pow_add] at mul
    have ub : 1000*q^(990+503) ≤ q^1495 := by
      apply (Nat.mul_le_mul_right (q^(990+503)) hq).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact hle.trans (mul.trans ub)
  · intro X hx p hp
    obtain ⟨c,hc,hl,t,ht,he,h⟩ := w.covers X hx p hp
    exact ⟨c,hc,hl,t,ht,he,(w.interval t c hc).mpr h⟩
end Branches

/-- A purely geometric input without any incidence bound or defect budget. -/
def BranchGoal : Prop := ∀ (S : Finset Point) (F : Finset (Finset Point)),
  (∀ X ∈ F, Support S X) → Nonempty (Branches S F)

theorem orders_of_branches (h : BranchGoal) : OrderGoal := by
  refine ⟨1000,?_⟩
  intro q hq S F hs hf hw
  obtain ⟨w⟩ := h S F (fun X hx => (hw X hx).1)
  exact ⟨w.orders hq hs hf (fun X hx => (hw X hx).2.2)⟩

theorem conditional_via_branches (conics : ConicGoal) (branches : BranchGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_via_orders conics (orders_of_branches branches) pencils grids

#print axioms Branches.orders
#print axioms conditional_via_branches
end Orchard.RealRows.TheoremC
