import research.translation.SweepBlocks
import research.translation.CRealBranches

/-! Parameterized sweep, ranking, and real-branch movement layer.
Generalizes `CSweep.Sweep` and `CRanking.Ranking` to free band width `h ≥ 1`
with per-track tag counts `tagBound c = variation c n / h + 1`, avoiding the
extra factor of `m` in `pieces.card`. Connects directly to the real algebraic
geometry already proved in `CRealGraphs`, `CSlots`, `CBranches`, and
`CRealBranches`. -/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC
open Orchard.Wiring (Before rank rank_lt Separates)

/-- Floor-division superadditivity over finite sums in `ℕ`. -/
theorem sum_div_le_div_sum {α : Type*} (s : Finset α) (f : α → ℕ) {h : ℕ} (hh : 0 < h) :
    (∑ x ∈ s, f x / h) ≤ (∑ x ∈ s, f x) / h := by
  rw [Nat.le_div_iff_mul_le hh, sum_mul]
  exact sum_le_sum fun x _ => Nat.div_mul_le_self (f x) h

/-- Parameterized sweep with free event count `T_ev`, band occupancy `h`, and
per-track tag budget summing to at most `M_tags`. -/
structure ParamSweep (F : Finset (Finset Point)) (T_ev h M_tags : ℕ) where
  tracks : Finset ℕ
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  event : ℕ → Point
  band : ℕ → ℕ
  lane : ℕ → ℕ → ℕ
  tag : ℕ → ℕ → ℕ
  tagBound : ℕ → ℕ
  tags : ∀ c ∈ tracks, ∀ i < T_ev, tag c i < tagBound c
  tags_sum : ∑ c ∈ tracks, tagBound c ≤ M_tags
  occupancy : ∀ t b, (tracks.filter fun c => lane c t = b).card ≤ h
  motion : ∀ c ∈ tracks, ∀ i < T_ev, ∀ j < T_ev, tag c i = tag c j →
    lane c i ≤ lane c j + 1
  ordered : ∀ c ∈ tracks, ∀ i t j, i ≤ t → t ≤ j → j < T_ev →
    band i = band j → tag c i = tag c j → band i = band t ∧ tag c i = tag c t
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < T_ev, event t = p ∧ lane c t = band t

namespace ParamSweep
variable {F : Finset (Finset Point)} {T_ev h M_tags : ℕ} (w : ParamSweep F T_ev h M_tags)

def slots (e : Piece) := (range T_ev).filter fun i =>
  w.tag e.1 i = e.2.1 ∧ w.band i % 2 = e.2.2 ∧ w.lane e.1 i = w.band i

def pool : Finset Piece :=
  w.tracks.biUnion fun c => (range (w.tagBound c) ×ˢ range 2).image fun kp => (c, kp)

def pieces : Finset Piece := w.pool.filter fun e => (w.slots e).Nonempty

def start (e : Piece) := if hn : (w.slots e).Nonempty then (w.slots e).min' hn else 0
def stop (e : Piece) := if hn : (w.slots e).Nonempty then (w.slots e).max' hn else 0

def active (t : ℕ) := w.pieces.filter fun e => w.start e ≤ t ∧ t ≤ w.stop e

private theorem mem_tracks_of_mem_pool {e : Piece} (he : e ∈ w.pool) : e.1 ∈ w.tracks := by
  obtain ⟨c, hc, hmem⟩ := mem_biUnion.mp he
  obtain ⟨kp, _, rfl⟩ := mem_image.mp hmem
  exact hc

theorem during {t : ℕ} {e : Piece} (he : e ∈ w.active t) :
    e.1 ∈ w.tracks ∧ w.tag e.1 t = e.2.1 ∧ w.band t % 2 = e.2.2 ∧
    w.lane e.1 t ≤ w.band t + 1 ∧ w.band t ≤ w.lane e.1 t + 1 := by
  obtain ⟨hmem, ha, hb⟩ := mem_filter.mp he
  obtain ⟨hpool, hn⟩ := mem_filter.mp hmem
  have hc := w.mem_tracks_of_mem_pool hpool
  have hi : w.start e ∈ w.slots e := by rw [start, dite_eq_left hn]; exact min'_mem _ _
  have hj : w.stop e ∈ w.slots e := by rw [stop, dite_eq_left hn]; exact max'_mem _ _
  obtain ⟨hi, hti, hbi, hli⟩ := mem_filter.mp hi
  obtain ⟨hj, htj, hbj, hlj⟩ := mem_filter.mp hj
  have ai := mem_range.mp hi
  have aj := mem_range.mp hj
  have et := hti.trans htj.symm
  have s := w.motion _ hc _ ai _ aj et
  have r := w.motion _ hc _ aj _ ai et.symm
  rw [hli, hlj] at s r
  have eb : w.band (w.start e) = w.band (w.stop e) := by omega
  obtain ⟨bt, tt⟩ := w.ordered _ hc _ t _ ha hb aj eb et
  have ht := hb.trans_lt aj
  have f := w.motion _ hc _ ai _ ht tt
  have g := w.motion _ hc _ ht _ ai tt.symm
  rw [hli, bt] at f g
  exact ⟨hc, tt.symm.trans hti, bt ▸ hbi, g, f⟩

theorem depth (t : ℕ) : (w.active t).card ≤ 3 * h := by
  let C := fun b => w.tracks.filter fun c => w.lane c t = b
  let b := w.band t
  have sub : Set.MapsTo (fun a : Piece => a.1) ↑(w.active t)
      (↑(C (b - 1) ∪ C b ∪ C (b + 1)) : Set ℕ) := by
    intro e he
    obtain ⟨hc, _, _, hl, hr⟩ := w.during he
    simp only [mem_coe, mem_union, C, mem_filter, b, hc, true_and]
    omega
  have inj : Set.InjOn (fun e : Piece => e.1) (↑(w.active t) : Set Piece) := by
    rintro ⟨a, i, j⟩ he ⟨c, k, l⟩ hf eq
    obtain ⟨_, h1, h2, _⟩ := w.during he
    obtain ⟨_, h3, h4, _⟩ := w.during hf
    change a = c at eq
    subst c
    exact Prod.ext rfl (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  apply (card_le_card_of_injOn _ sub inj).trans
  have hu := card_union_le (C (b - 1) ∪ C b) (C (b + 1))
  have hv := card_union_le (C (b - 1)) (C b)
  have c1 : (C (b - 1)).card ≤ h := w.occupancy t (b - 1)
  have c2 : (C b).card ≤ h := w.occupancy t b
  have c3 : (C (b + 1)).card ≤ h := w.occupancy t (b + 1)
  omega

theorem pieces_card_le : w.pieces.card ≤ 2 * M_tags := by
  calc
    w.pieces.card ≤ w.pool.card := card_filter_le _ _
    _ ≤ ∑ c ∈ w.tracks, ((range (w.tagBound c) ×ˢ range 2).image fun kp => (c, kp)).card :=
        card_biUnion_le
    _ ≤ ∑ c ∈ w.tracks, (range (w.tagBound c) ×ˢ range 2).card :=
        sum_le_sum fun _ _ => card_image_le
    _ = ∑ c ∈ w.tracks, w.tagBound c * 2 := by
        refine sum_congr rfl fun c _ => ?_
        rw [card_product, card_range, card_range]
    _ = 2 * ∑ c ∈ w.tracks, w.tagBound c := by
        rw [← sum_mul, Nat.mul_comm]
    _ ≤ 2 * M_tags := Nat.mul_le_mul_left 2 w.tags_sum

def schedule : ParamSchedule F T_ev (2 * M_tags) (3 * h) where
  event := w.event
  pieces := w.pieces
  label e := w.label e.1
  start := w.start
  stop := w.stop
  valid e he := w.valid _ (w.mem_tracks_of_mem_pool (mem_filter.mp he).1)
  size := w.pieces_card_le
  depth := w.depth
  covers := by
    intro X hx p hp
    obtain ⟨c, hc, hl, t, ht, he, hb⟩ := w.covers X hx p hp
    let e : Piece := (c, w.tag c t, w.band t % 2)
    have hs : t ∈ w.slots e := mem_filter.mpr ⟨mem_range.mpr ht, rfl, rfl, hb⟩
    have hn : (w.slots e).Nonempty := ⟨t, hs⟩
    have hpool : e ∈ w.pool := mem_biUnion.mpr ⟨c, hc, mem_image.mpr
      ⟨(w.tag c t, w.band t % 2), mem_product.mpr
        ⟨mem_range.mpr (w.tags c hc t ht),
         mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2))⟩, rfl⟩⟩
    have hmem : e ∈ w.pieces := mem_filter.mpr ⟨hpool, hn⟩
    refine ⟨e, hmem, hl, t, ht, he, ?_⟩
    rw [start, stop, dite_eq_left hn, dite_eq_left hn]
    exact ⟨min'_le _ _ hs, le_max' _ _ hs⟩

end ParamSweep

/-- Parameterized bounded-variation ranking of tracks over `T_time` sample
times, tracking total window volume `V_tot`, track count `M_tr`, and total
cumulative variation `M_mv`. -/
structure ParamRanking (F : Finset (Finset Point)) (T_time V_tot M_tr M_mv : ℕ) where
  tracks : Finset ℕ
  count : tracks.card ≤ M_tr
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  point : ℕ → Point
  base : ℕ → ℕ
  width : ℕ → ℕ
  volume : ∑ t ∈ range T_time, width t ≤ V_tot
  rank : ℕ → ℕ → ℕ
  variation : ℕ → ℕ → ℕ
  inject : ∀ t, Set.InjOn (fun c => rank c t) ↑tracks
  total_var : ∑ c ∈ tracks, variation c T_time ≤ M_mv
  mono : ∀ c ∈ tracks, Monotone (variation c)
  moves : ∀ c ∈ tracks, ∀ i j, i ≤ j →
    rank c i + variation c i ≤ rank c j + variation c j ∧
    rank c j + variation c i ≤ rank c i + variation c j
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < T_time, point t = p ∧ base t ≤ rank c t ∧ rank c t ≤ base t + width t

namespace ParamRanking
variable {F : Finset (Finset Point)} {T_time V_tot M_tr M_mv : ℕ}
  (w : ParamRanking F T_time V_tot M_tr M_mv)

def codes (h : ℕ) : Finset ℕ :=
  (range T_time).biUnion fun t =>
    (range (w.width t / h + 2)).image fun b => t + (T_time + 1) * (w.base t / h + b)

theorem codes_le {h : ℕ} (hh : 1 ≤ h) : (w.codes h).card ≤ 2 * T_time + V_tot / h := by
  have hh_pos : 0 < h := by omega
  calc
    (w.codes h).card
        ≤ ∑ t ∈ range T_time,
            ((range (w.width t / h + 2)).image fun b =>
              t + (T_time + 1) * (w.base t / h + b)).card := card_biUnion_le
    _ ≤ ∑ t ∈ range T_time, (w.width t / h + 2) :=
        sum_le_sum fun _ _ => card_image_le.trans (card_range _).le
    _ = (∑ t ∈ range T_time, w.width t / h) + 2 * T_time := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_comm]
    _ ≤ (∑ t ∈ range T_time, w.width t) / h + 2 * T_time :=
        Nat.add_le_add_right (sum_div_le_div_sum _ _ hh_pos) _
    _ ≤ V_tot / h + 2 * T_time :=
        Nat.add_le_add_right (Nat.div_le_div_right w.volume) _
    _ = 2 * T_time + V_tot / h := Nat.add_comm _ _

private def orderedCode (A : Finset ℕ) (i : ℕ) :=
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else A.sup id

private theorem ordered_mono (A : Finset ℕ) : Monotone (orderedCode A) := by
  intro i j hij
  unfold orderedCode
  split_ifs with h k
  · exact (A.orderEmbOfFin rfl).monotone (show (⟨i, h⟩ : Fin A.card) ≤ ⟨j, k⟩ from hij)
  · exact le_sup (f := id) (orderEmbOfFin_mem A rfl ⟨i, h⟩)
  · omega
  · exact le_rfl

private theorem ordered_mem (A : Finset ℕ) {i : ℕ} (hi : i < A.card) :
    orderedCode A i ∈ A := by
  unfold orderedCode
  rw [dite_eq_left hi]
  exact orderEmbOfFin_mem A rfl ⟨i, hi⟩

private theorem ordered_surj (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) :
    ∃ i < A.card, orderedCode A i = x := by
  have hr : x ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
  obtain ⟨i, rfl⟩ := hr
  exact ⟨i, i.2, by simp [orderedCode, i.2]⟩

private theorem gap {a b L : ℕ} (hp : 0 < L) (e : a / L = b / L) : a < b + L := by
  have x := Nat.mod_add_div a L
  have y := Nat.mod_add_div b L
  rw [e] at x
  have := Nat.mod_lt a hp
  omega

private theorem oneBand {a b L : ℕ} (hp : 0 < L) (h : a < b + L) : a / L ≤ b / L + 1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.add_mul, Nat.one_mul]
  have := Nat.div_add_mod' b L
  have := Nat.mod_lt b hp
  omega

private theorem span {a b d L : ℕ} (hp : 0 < L) (h : a ≤ b + d) :
    a / L < b / L + (d / L + 2) := by
  rw [Nat.div_lt_iff_lt_mul hp, Nat.add_mul, Nat.add_mul]
  have := Nat.div_add_mod' b L
  have := Nat.div_add_mod' d L
  have := Nat.mod_lt b hp
  have := Nat.mod_lt d hp
  omega

def sweep {h : ℕ} (hh : 1 ≤ h) :
    ParamSweep F (w.codes h).card h (M_tr + M_mv / h) := by
  have hL : 0 < h := by omega
  let D := T_time + 1
  let f := orderedCode (w.codes h)
  let time := fun i => f i % D
  let band := fun i => f i / D
  have order : Monotone band := fun _ _ hij => Nat.div_le_div_right (ordered_mono _ hij)
  have inside (i j) (hij : i ≤ j) (e : band i = band j) : time i ≤ time j := by
    have h1 : time i + D * band i = f i := Nat.mod_add_div _ _
    have h2 : time j + D * band j = f j := Nat.mod_add_div _ _
    rw [e] at h1
    have : f i ≤ f j := ordered_mono _ hij
    omega
  have time_lt (i) (hi : i < (w.codes h).card) : time i < T_time := by
    have hmem : f i ∈ w.codes h := ordered_mem (w.codes h) hi
    obtain ⟨t, ht, hmem'⟩ := mem_biUnion.mp hmem
    obtain ⟨b, _, heq⟩ := mem_image.mp hmem'
    have ht' : t < T_time := mem_range.mp ht
    have hltD : t < D := by unfold D; omega
    unfold time
    rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltD]
    exact ht'
  refine ⟨w.tracks, w.label, w.valid, fun i => w.point (time i), band,
    fun c i => w.rank c (time i) / h, fun c i => w.variation c (time i) / h,
    fun c => w.variation c T_time / h + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc i hi
    have hle : w.variation c (time i) ≤ w.variation c T_time :=
      w.mono c hc (time_lt i hi).le
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  · calc
      ∑ c ∈ w.tracks, (w.variation c T_time / h + 1)
          = (∑ c ∈ w.tracks, w.variation c T_time / h) + w.tracks.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ c ∈ w.tracks, w.variation c T_time) / h + M_tr :=
            Nat.add_le_add (sum_div_le_div_sum _ _ hL) w.count
      _ ≤ M_mv / h + M_tr :=
            Nat.add_le_add_right (Nat.div_le_div_right w.total_var) _
      _ = M_tr + M_mv / h := Nat.add_comm _ _
  · intro i b
    apply le_trans _ (card_range h).le
    apply card_le_card_of_injOn (fun c => w.rank c (time i) % h)
    · exact fun c _ => mem_range.mpr (Nat.mod_lt _ hL)
    intro c hc d hd e
    obtain ⟨hc, h1⟩ := mem_filter.mp hc
    obtain ⟨hd, h2⟩ := mem_filter.mp hd
    change w.rank c (time i) % h = w.rank d (time i) % h at e
    apply w.inject (time i) hc hd
    have a := Nat.mod_add_div (w.rank c (time i)) h
    have k := Nat.mod_add_div (w.rank d (time i)) h
    rw [h1, e] at a
    rw [h2] at k
    exact a.symm.trans k
  · intro c hc i _ j _ he
    apply oneBand hL
    have := gap hL he
    have := gap hL he.symm
    rcases le_total (time i) (time j) with hle | hle
    · have := w.moves _ hc _ _ hle
      omega
    · have := w.moves _ hc _ _ hle
      omega
  · intro c hc i t j hi hj _ hb he
    have bt := le_antisymm (order hi) ((order hj).trans_eq hb.symm).ge
    have h1 := w.mono c hc (inside _ _ hi bt)
    have h2 := w.mono c hc (inside _ _ hj (bt.symm.trans hb))
    exact ⟨bt, le_antisymm (Nat.div_le_div_right h1)
      ((Nat.div_le_div_right h2).trans_eq he.symm)⟩
  · intro X hx p hy
    obtain ⟨c, hc, hl, t, ht, he, ha, hb⟩ := w.covers X hx p hy
    let b := w.rank c t / h
    have lb : w.base t / h ≤ b := Nat.div_le_div_right ha
    have ub : b < w.base t / h + (w.width t / h + 2) := span hL hb
    have mem : t + D * b ∈ w.codes h :=
      mem_biUnion.mpr ⟨t, mem_range.mpr ht, mem_image.mpr
        ⟨b - w.base t / h, mem_range.mpr (by omega), by rw [Nat.add_sub_of_le lb]⟩⟩
    obtain ⟨i, hi, hf⟩ := ordered_surj _ mem
    change f i = _ at hf
    have lt : t < D := by unfold D; omega
    have ti : time i = t := by
      unfold time
      rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    refine ⟨c, hc, hl, i, hi, by rw [ti, he], ?_⟩
    unfold band
    rw [ti, hf, Nat.add_mul_div_left _ _ (by omega : 0 < D), Nat.div_eq_of_lt lt, zero_add]

end ParamRanking

private theorem drift_aux (k : ℕ → ℕ → ℝ) (c d i j : ℕ) (h : i ≤ j) :
    (changes k c d i).card ≤ (changes k c d j).card ∧
    (if k i d < k i c then 1 else 0) + (changes k c d i).card ≤
      (if k j d < k j c then 1 else 0) + (changes k c d j).card ∧
    (if k j d < k j c then 1 else 0) + (changes k c d i).card ≤
      (if k i d < k i c then 1 else 0) + (changes k c d j).card := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ j _ ih =>
    have hj : j ∉ changes k c d j := fun h =>
      (Nat.lt_irrefl j) (mem_range.mp (mem_filter.mp h).1)
    have he : (changes k c d (j + 1)).card = (changes k c d j).card +
        if ¬ (k j d < k j c ↔ k (j + 1) d < k (j + 1) c) then 1 else 0 := by
      unfold changes at *
      rw [range_add_one, filter_insert]
      split <;> simp_all
    rw [he]
    split_ifs at * <;> first | omega | tauto

private theorem strict_before {D : Finset ℕ} {key : ℕ → ℕ → ℝ} {a b : ℕ} (t : ℕ)
    (ha : a ∈ D) (h : key t a < key t b) :
    (before D key a t).card < (before D key b t).card := by
  apply card_lt_card
  refine ⟨fun _ hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.trans h⟩, ?_⟩
  intro sub
  exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨ha, h⟩))).2

/-- Construct a tight `ParamRanking` directly from the real algebraic geometry
already proved in `CRealGraphs`, `CSlots`, `CBranches`, and `CRealBranches`:
- `tracks.card = 3 * F.card`
- `∑ t < S.card, width t ≤ ∑ X ∈ F, X.card` (at most 1 slot per curve hits `level t`)
- `∑ c ∈ tracks, variation c S.card ≤ 594 * F.card ^ 2` (`66` flips per pair of tracks). -/
theorem exists_paramRanking (S : Finset Point) (F : Finset (Finset Point))
    (hs : ∀ X ∈ F, Support S X) :
    Nonempty (ParamRanking F S.card (∑ X ∈ F, X.card) (3 * F.card) (594 * F.card ^ 2)) := by
  have graph (X) (hx : X ∈ F) := realize (hs X hx)
  choose G hg using graph
  obtain ⟨v, hv, hmem, honto, hmono⟩ := samples S
  obtain ⟨b, hb⟩ := (S.image Prod.snd).exists_le
  obtain ⟨a, ha⟩ := (S.image fun p => -p.2).exists_le
  have box (p) (hp : p ∈ S) : p.2 ∈ Set.Icc (-a) b :=
    ⟨neg_le.mp (ha _ (mem_image_of_mem _ hp)), hb _ (mem_image_of_mem _ hp)⟩
  let C := range (F.card * 3)
  let label := fun c : ℕ => if hc : c / 3 < F.card then
    (F.equivFin.symm ⟨c / 3, hc⟩).val else ∅
  have valid (c) (hc : c ∈ C) : label c ∈ F := by
    have ht := mem_range.mp hc
    have e : c / 3 < F.card := by omega
    unfold label
    rw [dite_eq_left e]
    exact Subtype.property _
  let height := fun (t c : ℕ) => if h : label c ∈ F then
    (G (label c) h).toFibre.slot (-a) b (c % 3) (v t).1 else 0
  have ht (t c) (hc : c ∈ C) :
      height t c = (G (label c) (valid c hc)).toFibre.slot (-a) b (c % 3) (v t).1 := by
    unfold height
    rw [dite_eq_left (valid c hc)]
  have hsound : ∀ t < S.card, ∀ c ∈ C, height t c = (v t).2 → v t ∈ label c := by
    intro t h c hc he
    rw [ht t c hc] at he
    have eq := hg (label c) (valid c hc)
    unfold Realizes at eq
    have hm := hmem t h
    exact eq.symm ▸ mem_filter.mpr ⟨hm, Fibre.sound (box _ hm).2 he⟩
  have hcovers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ C, label c = X ∧
      ∃ t < S.card, v t = p ∧ height t c = (v t).2 := by
    intro X hx p hp
    have hm := (hs X hx).sub hp
    obtain ⟨t, ht', e⟩ := honto p hm
    have hp' : (G X hx).f p.1 p.2 = 0 := by
      have eq := hg X hx
      unfold Realizes at eq
      rw [eq] at hp
      exact (mem_filter.mp hp).2
    obtain ⟨k, hk, hval⟩ := (G X hx).toFibre.represents
      ((G X hx).toFibre.mem.mpr ⟨box p hm, hp'⟩)
    let i := F.equivFin ⟨X, hx⟩
    let c := i.val * 3 + k
    have hi := i.isLt
    have hc : c ∈ C := mem_range.mpr (by unfold c; omega)
    have div : c / 3 = i.val := by unfold c; omega
    have mod : c % 3 = k := by unfold c; omega
    have el : label c = X := by
      unfold label
      rw [dite_eq_left (show c / 3 < F.card by omega)]
      have ei : (⟨c / 3, by omega⟩ : Fin F.card) = i := Fin.ext div
      rw [ei]
      exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨X, hx⟩)
    refine ⟨c, hc, el, t, ht', e, ?_⟩
    rw [ht t c hc, e, mod]
    have ge : G (label c) (valid c hc) = G X hx := by congr
    rwa [ge]
  have hcross66 : ∀ c ∈ C, ∀ d ∈ C, ∀ n : ℕ, ((range n).filter fun i =>
      ¬ (Before (height i) Nat.cast d c ↔ Before (height (i + 1)) Nat.cast d c)).card ≤ 66 := by
    intro c hc d hd n
    have same : label d = label c → G (label d) (valid d hd) = G (label c) (valid c hc) :=
      fun e => by congr
    obtain ⟨E, he, hcmp⟩ := comparison (hg _ (valid d hd)) (hg _ (valid c hc)) same
      (-a) b (d % 3) (c % 3) ((d : ℝ) < c)
    have hle := change_bound _ hmono _ E hcmp n
    apply le_trans _ (hle.trans (by omega : E.card * 2 ≤ 66))
    apply card_le_card
    intro i hi
    simp only [mem_filter, Wiring.Before, ht _ c hc, ht _ d hd] at hi
    exact mem_filter.mpr hi
  -- Package as a `Branches S F` to reuse `Branches.sep`, `Branches.lt_key`, `Branches.interval`.
  let br : Branches S F :=
    ⟨C, by unfold C; rw [card_range]; omega, label, valid, v, hv, height, fun t => (v t).2,
      hsound, hcovers, fun c hc d hd n => (hcross66 c hc d hd n).trans (by decide)⟩
  have hCcard : C.card = 3 * F.card := by unfold C; rw [card_range]; omega
  -- Key injectivity of `br.key t` on `C`.
  have hinjKey : ∀ t, Set.InjOn (br.key t) ↑C := by
    intro t c hc d hd e
    rcases (br.sep t).cases hc hd with rfl | hlt | hgt
    · rfl
    · exact False.elim (((br.lt_key t c d hc hd).mpr hlt).ne e)
    · exact False.elim (((br.lt_key t d c hd hc).mpr hgt).ne e.symm)
  -- At most one track per curve hits `level t = (v t).2` at each `t < S.card`.
  have hlabel_inj (t) (ht' : t < S.card) :
      Set.InjOn label ↑(C.filter fun c => height t c = (v t).2) := by
    intro c hc d hd hlab
    obtain ⟨hcC, hce⟩ := mem_filter.mp hc
    obtain ⟨hdC, hde⟩ := mem_filter.mp hd
    have hcd3 : c / 3 = d / 3 := by
      have hc3 : c / 3 < F.card := by have := mem_range.mp hcC; omega
      have hd3 : d / 3 < F.card := by have := mem_range.mp hdC; omega
      have hsub : F.equivFin.symm ⟨c / 3, hc3⟩ = F.equivFin.symm ⟨d / 3, hd3⟩ := by
        apply Subtype.ext
        simpa only [label, dite_eq_left hc3, dite_eq_left hd3] using hlab
      exact congrArg Fin.val (F.equivFin.symm.injective hsub)
    have hce' := ht t c hcC ▸ hce
    have hde' := ht t d hdC ▸ hde
    have hGeq : G (label d) (valid d hdC) = G (label c) (valid c hcC) := by
      have hlab' : label d = label c := hlab.symm
      congr
    rw [hGeq] at hde'
    let fib := (G (label c) (valid c hcC)).toFibre
    let R := fib.roots (-a) b (v t).1
    have hyb : (v t).2 ≤ b := (box (v t) (hmem t ht')).2
    have hclt : c % 3 < R.card := by
      by_contra hge
      have : fib.slot (-a) b (c % 3) (v t).1 = b + 1 := by
        unfold Fibre.slot; rw [dite_eq_right hge]
      linarith
    have hdlt : d % 3 < R.card := by
      by_contra hge
      have : fib.slot (-a) b (d % 3) (v t).1 = b + 1 := by
        unfold Fibre.slot; rw [dite_eq_right hge]
      linarith
    have hslotEq : R.orderEmbOfFin rfl ⟨c % 3, hclt⟩ = R.orderEmbOfFin rfl ⟨d % 3, hdlt⟩ := by
      have h1 : fib.slot (-a) b (c % 3) (v t).1 = R.orderEmbOfFin rfl ⟨c % 3, hclt⟩ := by
        unfold Fibre.slot; rw [dite_eq_left hclt]
      have h2 : fib.slot (-a) b (d % 3) (v t).1 = R.orderEmbOfFin rfl ⟨d % 3, hdlt⟩ := by
        unfold Fibre.slot; rw [dite_eq_left hdlt]
      linarith
    have hmod : c % 3 = d % 3 :=
      congrArg Fin.val ((R.orderEmbOfFin rfl).injective hslotEq)
    omega
  -- Window volume `∑ t < S.card, width t ≤ ∑ X ∈ F, X.card`.
  let lower := fun t => 2 * (br.low t : ℝ)
  let upper := fun t => 2 * (br.high t : ℝ)
  let base := fun t => (C.filter fun d => br.key t d < lower t).card
  let width := fun t => (C.filter fun d => lower t ≤ br.key t d ∧ br.key t d ≤ upper t).card
  have hvol : ∑ t ∈ range S.card, width t ≤ ∑ X ∈ F, X.card := by
    have hstep1 (t) (ht' : t ∈ range S.card) :
        width t ≤ (F.filter fun X => v t ∈ X).card := by
      have heq : (C.filter fun d => lower t ≤ br.key t d ∧ br.key t d ≤ upper t) =
          (C.filter fun d => height t d = (v t).2) := by
        ext d
        simp only [mem_filter]
        exact and_congr_right fun hd => br.interval t d hd
      change (C.filter fun d => lower t ≤ br.key t d ∧ br.key t d ≤ upper t).card ≤ _
      rw [heq]
      apply card_le_card_of_injOn label
      · intro c hc
        obtain ⟨hcC, hce⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨valid c hcC, hsound t (mem_range.mp ht') c hcC hce⟩
      · exact hlabel_inj t (mem_range.mp ht')
    apply (sum_le_sum hstep1).trans
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun X _ => ?_
    rw [← card_filter]
    exact card_le_card_of_injOn v
      (fun t ht' => (mem_filter.mp ht').2)
      (hv.mono (filter_subset _ _))
  -- Total variation bound `∑ c ∈ C, ∑ d ∈ C, (changes br.key c d S.card).card ≤ 594 * F.card^2`.
  have hflips : ∀ c ∈ C, ∀ d ∈ C, ∀ t, (changes br.key c d t).card ≤ 66 := by
    intro c hc d hd t
    unfold changes
    simp_rw [br.lt_key _ d c hd hc]
    exact hcross66 c hc d hd t
  have htotvar :
      (∑ c ∈ C, ∑ d ∈ C, (changes br.key c d S.card).card) ≤ 594 * F.card ^ 2 := by
    have hinner (c) (hc : c ∈ C) :
        (∑ d ∈ C, (changes br.key c d S.card).card) ≤ C.card * 66 :=
      sum_le_card_nsmul _ _ _ fun d hd => hflips c hc d hd S.card
    calc
      (∑ c ∈ C, ∑ d ∈ C, (changes br.key c d S.card).card)
          ≤ C.card * (C.card * 66) := sum_le_card_nsmul _ _ _ hinner
      _ = 594 * F.card ^ 2 := by rw [hCcard]; ring
  refine ⟨⟨C, hCcard.le, label, valid, v, base, width, hvol,
    fun c t => (before C br.key c t).card,
    fun c t => ∑ d ∈ C, (changes br.key c d t).card,
    ?_, htotvar, ?_, ?_, ?_⟩⟩
  · intro t c hc d hd he
    rcases lt_trichotomy (br.key t c) (br.key t d) with hlt | heq | hgt
    · exact False.elim ((strict_before t hc hlt).ne he)
    · exact hinjKey t hc hd heq
    · exact False.elim ((strict_before t hd hgt).ne he.symm)
  · intro c _ i j hij
    exact sum_le_sum fun d _ => (drift_aux br.key c d i j hij).1
  · intro c _ i j hij
    unfold before
    simp only [card_filter, ← sum_add_distrib]
    exact ⟨sum_le_sum fun d _ => (drift_aux br.key c d i j hij).2.1,
      sum_le_sum fun d _ => (drift_aux br.key c d i j hij).2.2⟩
  · intro X hx p hp
    obtain ⟨c, hc, hx', t, ht', he, hval⟩ := hcovers X hx p hp
    obtain ⟨hl, hu⟩ := (br.interval t c hc).mpr hval
    refine ⟨c, hc, hx', t, ht', he, card_le_card ?_, ?_⟩
    · intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, lt_of_lt_of_le (mem_filter.mp hd).2 hl⟩
    · apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro d hd
      obtain ⟨hd, hlt⟩ := mem_filter.mp hd
      rcases lt_or_ge (br.key t d) (lower t) with hlt' | hge'
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hd, hlt'⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hd, hge', hlt.le.trans hu⟩))

/-- Parameterized sweep existence for any finite point set `S`, family `F` of
supports on `S`, and any band width `h ≥ 1`. -/
theorem exists_paramSweep (S : Finset Point) (F : Finset (Finset Point))
    (hs : ∀ X ∈ F, Support S X) {h : ℕ} (hh : 1 ≤ h) :
    ∃ T_ev : ℕ, T_ev ≤ 2 * S.card + (∑ X ∈ F, X.card) / h ∧
      Nonempty (ParamSweep F T_ev h (3 * F.card + 594 * F.card ^ 2 / h)) := by
  obtain ⟨rk⟩ := exists_paramRanking S F hs
  exact ⟨(rk.codes h).card, rk.codes_le hh, ⟨rk.sweep hh⟩⟩

#print axioms ParamSweep.during
#print axioms ParamSweep.depth
#print axioms ParamSweep.pieces_card_le
#print axioms ParamSweep.schedule
#print axioms ParamRanking.codes_le
#print axioms ParamRanking.sweep
#print axioms exists_paramRanking
#print axioms exists_paramSweep

end Orchard.RealRows.TheoremC
