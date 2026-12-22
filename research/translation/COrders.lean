import research.translation.CRanking

/-! A finite order criterion. At a sample time only one interval of tracks
is read. The relative order of two tracks has boundedly many changes.
The missing real-geometry step is to supply these orders. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

def before (D : Finset ℕ) (key : ℕ → ℕ → ℝ) (c t : ℕ) :=
  D.filter fun d => key t d < key t c

def changes (key : ℕ → ℕ → ℝ) (c d t : ℕ) :=
  (range t).filter fun i => ¬ (key i d < key i c ↔ key (i+1) d < key (i+1) c)

structure Orders (F : Finset (Finset Point)) (q : ℕ) where
  tracks : Finset ℕ
  count : tracks.card ≤ 1000 * q^990
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  times : ℕ
  length : times ≤ q^1001
  point : ℕ → Point
  key : ℕ → ℕ → ℝ
  inject : ∀ t, Set.InjOn (key t) ↑tracks
  flips : ∀ c ∈ tracks, ∀ d ∈ tracks, ∀ t, (changes key c d t).card ≤ 1000
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  volume : (∑ t ∈ range times,
    (tracks.filter fun c => lower t ≤ key t c ∧ key t c ≤ upper t).card) ≤ q^1495
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < times, point t = p ∧ lower t ≤ key t c ∧ key t c ≤ upper t

namespace Orders
variable {F : Finset (Finset Point)} {q : ℕ} (w : Orders F q)

private theorem drift (k : ℕ → ℕ → ℝ) (c d i j : ℕ) (h : i ≤ j) :
    (changes k c d i).card ≤ (changes k c d j).card ∧
    (if k i d < k i c then 1 else 0) + (changes k c d i).card ≤
      (if k j d < k j c then 1 else 0) + (changes k c d j).card ∧
    (if k j d < k j c then 1 else 0) + (changes k c d i).card ≤
      (if k i d < k i c then 1 else 0) + (changes k c d j).card := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ j _ ih =>
    have hj : j ∉ changes k c d j := fun h => (Nat.lt_irrefl j) (mem_range.mp (mem_filter.mp h).1)
    have he : (changes k c d (j+1)).card = (changes k c d j).card +
        if ¬ (k j d < k j c ↔ k (j+1) d < k (j+1) c) then 1 else 0 := by
      unfold changes at *
      rw [range_add_one,filter_insert]
      split <;> simp_all
    rw [he]
    split_ifs at * <;> first | omega | tauto

private theorem strict {a b : ℕ} (t) (ha : a ∈ w.tracks) (h : w.key t a < w.key t b) :
    (before w.tracks w.key a t).card < (before w.tracks w.key b t).card := by
  apply card_lt_card
  refine ⟨fun _ hc => mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.trans h⟩,?_⟩
  intro sub
  exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨ha,h⟩))).2

def ranking (hq : 1000001 ≤ q) : Ranking F q := by
  have qp : 0 < q := by omega
  have ht := w.count
  have hm : 1000000*q^990 < q^991 := by
    rw [pow_succ' q 990]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos qp _)
  refine ⟨w.tracks,by omega,w.label,w.valid,w.times,w.length,w.point,
    fun t => (w.tracks.filter fun d => w.key t d < w.lower t).card,
    fun t => (w.tracks.filter fun d => w.lower t ≤ w.key t d ∧ w.key t d ≤ w.upper t).card,
    w.volume,fun c t => (before w.tracks w.key c t).card,
    fun c t => ∑ d ∈ w.tracks, (changes w.key c d t).card,?_,?_,?_,?_,?_⟩
  · intro t a ha b hb he
    rcases lt_trichotomy (w.key t a) (w.key t b) with h|h|h
    · exact False.elim ((w.strict t ha h).ne he)
    · exact w.inject t ha hb h
    exact False.elim ((w.strict t hb h).ne he.symm)
  · intro c hc t
    have h : (∑ d ∈ w.tracks, (changes w.key c d t).card) ≤ w.tracks.card * 1000 :=
      sum_le_card_nsmul _ _ _ fun d hd => w.flips c hc d hd t
    omega
  · intro c _ i j hij
    exact sum_le_sum fun d _ => (drift w.key c d i j hij).1
  · intro c _ i j hij
    unfold before
    simp only [card_filter,← sum_add_distrib]
    constructor
    · exact sum_le_sum fun d _ => (drift w.key c d i j hij).2.1
    · exact sum_le_sum fun d _ => (drift w.key c d i j hij).2.2
  · intro X hx p hp
    obtain ⟨c,hc,hx',t,ht',he,hl,hu⟩ := w.covers X hx p hp
    refine ⟨c,hc,hx',t,ht',he,card_le_card ?_,?_⟩
    · intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1,lt_of_lt_of_le (mem_filter.mp hd).2 hl⟩
    · apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      rcases lt_or_ge (w.key t d) (w.lower t) with h|h
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hd,h⟩))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hd,h,he.le.trans hu⟩))
end Orders

def OrderGoal : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (S : Finset Point) (F : Finset (Finset Point)),
    S.card ≤ q^1001 → F.card = q^990 →
    (∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503) → Nonempty (Orders F q)

theorem ranking_of_orders (h : OrderGoal) : RankingGoal := by
  obtain ⟨q₀,hg⟩ := h
  refine ⟨max 1000001 q₀,?_⟩
  intro q hq S F hs hf hw
  obtain ⟨w⟩ := hg q (by omega) S F hs hf hw
  exact ⟨w.ranking (by omega)⟩

theorem incidence_of_orders (h : OrderGoal) : IncidenceGoal :=
  incidence_of_sweep (sweep_of_ranking (ranking_of_orders h))

theorem conditional_via_orders (conics : ConicGoal) (orders : OrderGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_C conics (incidence_of_orders orders) pencils grids

#print axioms Orders.ranking
#print axioms conditional_via_orders
end Orchard.RealRows.TheoremC
