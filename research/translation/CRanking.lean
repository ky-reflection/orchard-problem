import research.translation.CSweep
import Mathlib.Data.Finset.Sort

/-! The remaining input for the incidence route is a bounded-variation
ordering of the traces. The rank window can contain extra tracks.
All indices and inequalities here are discrete. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

structure Ranking (F : Finset (Finset Point)) (q : ℕ) where
  tracks : Finset ℕ
  count : tracks.card ≤ q^991
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  times : ℕ
  length : times ≤ q^1001
  point : ℕ → Point
  base : ℕ → ℕ
  width : ℕ → ℕ
  volume : ∑ t ∈ range times, width t ≤ q^1495
  rank : ℕ → ℕ → ℕ
  variation : ℕ → ℕ → ℕ
  inject : ∀ t, Set.InjOn (fun c => rank c t) ↑tracks
  bound : ∀ c ∈ tracks, ∀ t, variation c t < q^991
  mono : ∀ c ∈ tracks, Monotone (variation c)
  moves : ∀ c ∈ tracks, ∀ i j, i ≤ j →
    rank c i + variation c i ≤ rank c j + variation c j ∧
    rank c j + variation c i ≤ rank c i + variation c j
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < times, point t = p ∧ base t ≤ rank c t ∧ rank c t ≤ base t + width t

namespace Ranking
variable {F : Finset (Finset Point)} {q : ℕ} (w : Ranking F q)

def codes (L : ℕ) :=
  (range w.times).biUnion fun t =>
    (range (w.width t / L + 2)).image fun b => t + (w.times+1) * (w.base t/L+b)

theorem codes_le (hq : 3 ≤ q) : (w.codes (q^510)).card ≤ q^1002 := by
  have hp : 0 < q := by omega
  let L := q^510
  have h1 : (w.codes L).card ≤ ∑ t ∈ range w.times, (w.width t/L+2) := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun t _ => card_image_le.trans (card_range _).le
  have h2 : (∑ t ∈ range w.times, w.width t/L)*L ≤ q^1495 := by
    rw [sum_mul]
    exact (sum_le_sum fun t _ => Nat.div_mul_le_self (w.width t) L).trans w.volume
  have h3 : (∑ t ∈ range w.times, w.width t/L) ≤ q^1001 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 510)
    apply h2.trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at h1
  apply h1.trans
  rw [pow_succ' q 1001]
  have := Nat.mul_le_mul_right (q^1001) hq
  have := w.length
  omega

private def orderedCode (A : Finset ℕ) (i : ℕ) :=
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else A.sup id

private theorem ordered_mono (A : Finset ℕ) : Monotone (orderedCode A) := by
  intro i j hij
  unfold orderedCode
  split_ifs with h k
  · exact (A.orderEmbOfFin rfl).monotone (show (⟨i,h⟩ : Fin A.card) ≤ ⟨j,k⟩ from hij)
  · exact le_sup (f := id) (orderEmbOfFin_mem A rfl ⟨i,h⟩)
  · omega
  · exact le_rfl

private theorem ordered_surj (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) :
    ∃ i < A.card, orderedCode A i = x := by
  have hr : x ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
  obtain ⟨i,rfl⟩ := hr
  exact ⟨i,i.2,by simp [orderedCode,i.2]⟩

private theorem gap {a b L : ℕ} (hp : 0 < L) (e : a/L = b/L) : a < b+L := by
  have x := Nat.mod_add_div a L
  have y := Nat.mod_add_div b L
  rw [e] at x
  have := Nat.mod_lt a hp
  omega

private theorem oneBand {a b L : ℕ} (hp : 0 < L) (h : a < b+L) : a/L ≤ b/L+1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul,Nat.add_mul,Nat.one_mul]
  have := Nat.div_add_mod' b L
  have := Nat.mod_lt b hp
  omega

private theorem span {a b d L : ℕ} (hp : 0 < L) (h : a ≤ b+d) :
    a/L < b/L + (d/L+2) := by
  rw [Nat.div_lt_iff_lt_mul hp,Nat.add_mul,Nat.add_mul]
  have := Nat.div_add_mod' b L
  have := Nat.div_add_mod' d L
  have := Nat.mod_lt b hp
  have := Nat.mod_lt d hp
  omega

def sweep (hq : 3 ≤ q) : Sweep F q := by
  have hp : 0 < q := by omega
  let L := q^510
  have hL : 0 < L := pow_pos hp _
  let D := w.times+1
  let f := orderedCode (w.codes L)
  let time := fun i => f i % D
  let band := fun i => f i / D
  have order : Monotone band := fun _ _ h => Nat.div_le_div_right (ordered_mono _ h)
  have inside (i j) (h : i ≤ j) (e : band i = band j) : time i ≤ time j := by
    have h1 : time i + D*band i = f i := Nat.mod_add_div _ _
    have h2 : time j + D*band j = f j := Nat.mod_add_div _ _
    rw [e] at h1
    have : f i ≤ f j := ordered_mono _ h
    omega
  refine ⟨w.tracks,w.count,w.label,w.valid,fun i => w.point (time i),band,
    fun c i => w.rank c (time i)/L,fun c i => w.variation c (time i)/L,?_,?_,?_,?_,?_⟩
  · intro c hc i _
    rw [Nat.div_lt_iff_lt_mul hL]
    unfold L
    rw [← pow_add]
    exact w.bound c hc _
  · intro i b
    apply le_trans _ (card_range L).le
    apply card_le_card_of_injOn (fun c => w.rank c (time i)%L)
    · exact fun c _ => mem_range.mpr (Nat.mod_lt _ hL)
    intro c hc d hd e
    obtain ⟨hc,h1⟩ := mem_filter.mp hc
    obtain ⟨hd,h2⟩ := mem_filter.mp hd
    change w.rank c (time i)%L = w.rank d (time i)%L at e
    apply w.inject (time i) hc hd
    have a := Nat.mod_add_div (w.rank c (time i)) L
    have k := Nat.mod_add_div (w.rank d (time i)) L
    rw [h1,e] at a
    rw [h2] at k
    exact a.symm.trans k
  · intro c hc i _ j _ he
    apply oneBand hL
    have := gap hL he
    have := gap hL he.symm
    rcases le_total (time i) (time j) with h|h
    · have := w.moves _ hc _ _ h
      omega
    · have := w.moves _ hc _ _ h
      omega
  · intro c hc i t j hi hj _ hb he
    have bt := le_antisymm (order hi) ((order hj).trans_eq hb.symm).ge
    have h1 := w.mono c hc (inside _ _ hi bt)
    have h2 := w.mono c hc (inside _ _ hj (bt.symm.trans hb))
    exact ⟨bt,le_antisymm (Nat.div_le_div_right h1) ((Nat.div_le_div_right h2).trans_eq he.symm)⟩
  · intro X hx p hy
    obtain ⟨c,hc,hl,t,ht,he,ha,hb⟩ := w.covers X hx p hy
    let b := w.rank c t/L
    have lb : w.base t/L ≤ b := Nat.div_le_div_right ha
    have ub : b < w.base t/L + (w.width t/L + 2) := span hL hb
    have mem : t+D*b ∈ w.codes L := by
      exact mem_biUnion.mpr ⟨t,mem_range.mpr ht,mem_image.mpr
        ⟨b-w.base t/L,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lb]⟩⟩
    obtain ⟨i,hi,hf⟩ := ordered_surj _ mem
    change f i = _ at hf
    have lt : t < D := by unfold D; omega
    have ti : time i = t := by
      unfold time
      rw [hf,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    refine ⟨c,hc,hl,i,hi.trans_le (w.codes_le hq),by rw [ti,he],?_⟩
    unfold band
    rw [ti,hf,Nat.add_mul_div_left _ _ (by omega : 0 < D),Nat.div_eq_of_lt lt,zero_add]
end Ranking

def RankingGoal : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (S : Finset Point) (F : Finset (Finset Point)),
    S.card ≤ q^1001 → F.card = q^990 →
    (∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503) → Nonempty (Ranking F q)

theorem sweep_of_ranking (h : RankingGoal) : SweepGoal := by
  obtain ⟨q₀,hg⟩ := h
  refine ⟨max 3 q₀,?_⟩
  intro q hq S F hs hf hw
  obtain ⟨w⟩ := hg q (by omega) S F hs hf hw
  exact ⟨w.sweep (by omega)⟩

theorem conditional_via_ranking (conics : ConicGoal) (ranking : RankingGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_via_sweep conics (sweep_of_ranking ranking) pencils grids

#print axioms Ranking.sweep
#print axioms conditional_via_ranking
end Orchard.RealRows.TheoremC
