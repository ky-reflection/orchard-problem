import research.translation.PPack

/-!
# Good-Point Filtered Active Sets and Self-Supply (Phase 7.1B, Section 3.1)

A witness `(d, i)` is `GoodLive` when `d.q i` has defect degree at most `Δ` and
lies inside a contiguous `t`-window of interior indices `{1, ..., d.m - 2}` of `d`
in which at least half the points have defect degree at most `Δ`.

Crucially, every low-defect point `d.q (a + k)` in that same window satisfies
`GoodLive` via the *same* run `d`, window start `a`, and upright certificates.
Consequently `goodActive S t Δ g` is self-supplying (no two-tier mismatch):
every `y ∈ goodActive S t Δ g` has at least `(t + 1) / 2` `close S t g y`
neighbours inside `goodActive S t Δ g` itself.

Moreover, any `Upright` witness with `t + 3 ≤ d.m` in a pole chart `Pole S O g`
already places `d.q i` in `reach S t O`, giving the unconditional inclusions
`goodActive S t Δ g ⊆ active S t g ⊆ reach S t O`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)

variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}
variable {g : Rechart} {t Δ i : ℕ} {d : Run} {b c : ℝ}

/-- A contiguous length-`t` window `[a, a + t)` inside `{1, ..., d.m - 2}`
containing `i`, in which at least half of the `q`-points have defect degree `≤ Δ`. -/
def GoodWindow (S : Finset Point) (t Δ : ℕ) (d : Run) (i : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a + t < d.m ∧ a ≤ i ∧ i < a + t ∧
    t ≤ 2 * ((range t).filter fun k => defectDegree S (d.q (a + k)) ≤ Δ).card

theorem GoodWindow.pos (hw : GoodWindow S t Δ d i) : 0 < t := by
  obtain ⟨a, _, _, hai, hia, _⟩ := hw
  omega

theorem GoodWindow.bounds (hw : GoodWindow S t Δ d i) : 0 < i ∧ i + 1 < d.m := by
  obtain ⟨a, ha0, ham, hai, hia, _⟩ := hw
  omega

/-- Filtered analogue of `Live`: requires `defectDegree S y ≤ Δ` and a
`GoodWindow` on `d` covering the witness index `i`. -/
def GoodLive (S : Finset Point) (t Δ : ℕ) (g : Rechart) (x y z : Point) : Prop :=
  defectDegree S y ≤ Δ ∧
  ∃ (d : Run) (i : ℕ) (b c : ℝ),
    Rechart.Upright S g x d b c ∧
    Rechart.Upright S g x d.flip c b ∧
    0 < i ∧ i + 1 < d.m ∧
    d.q i = y ∧ d.r i = z ∧
    t + 3 ≤ d.m ∧
    GoodWindow S t Δ d i

/-- Points of `S` carrying a `GoodLive` witness in chart `g`. -/
def goodActive (S : Finset Point) (t Δ : ℕ) (g : Rechart) : Finset Point :=
  S.filter fun y => ∃ x z, GoodLive S t Δ g x y z

theorem GoodLive.low_defect (h : GoodLive S t Δ g x y z) : defectDegree S y ≤ Δ :=
  h.1

theorem GoodLive.live (h : GoodLive S t Δ g x y z) : Live S t g x y z := by
  obtain ⟨_, d, i, b, c, u, flip, hi, hj, hq, hr, ht, _⟩ := h
  exact ⟨d, i, b, c, u, flip, hi, hj, hq, hr, ht⟩

theorem GoodLive.mem (h : GoodLive S t Δ g x y z) : y ∈ goodActive S t Δ g := by
  refine mem_filter.mpr ⟨?_, x, z, h⟩
  obtain ⟨_, d, i, b, c, u, _, _, hj, rfl, _, _, _⟩ := h
  exact (u.valid.central i (by omega)).q_mem

theorem GoodLive.vertical {T : Triples}
    (h : ∀ x y z, T x y z → GoodLive S t Δ g x y z) : Vertical S T :=
  Live.vertical fun x y z hT => (h x y z hT).live

theorem GoodLive.of_sync {w : Sync.View S x y z} (f : Sync.Frame S x y z A B C)
    (e : Sync.Aligned w A B C) (l : t + 3 ≤ w.d.m) (o : Normal O) (h : Pole S O g)
    (a : On O A) (b : On O B) (c : On O C)
    (hy : defectDegree S y ≤ Δ) (hw : GoodWindow S t Δ w.d w.i) :
    GoodLive S t Δ g x y z := by
  have k : Walk S A C B x w.d.flip :=
    ⟨axis_in f.1, axis_in f.2.2.1, axis_in f.2.1, f.2.2.2.2.2.symm, f.2.2.2.2.1.symm,
      f.1.center, e.2.1, w.valid.flip, w.traced.flip, fun j hj => (e.2.2 j hj).symm⟩
  exact ⟨hy, w.d, w.i, _, _, upright (walk f e) o h a b c, upright k o h a c b,
    w.prev, w.next, w.left, w.right, l, hw⟩

theorem goodActive_subset (S : Finset Point) (t Δ : ℕ) (g : Rechart) :
    goodActive S t Δ g ⊆ S :=
  filter_subset _ _

theorem goodActive_subset_active (S : Finset Point) (t Δ : ℕ) (g : Rechart) :
    goodActive S t Δ g ⊆ active S t g := by
  intro y hy
  obtain ⟨hyS, x, z, hgl⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyS, x, z, hgl.live⟩

theorem goodActive_low_defect (hy : y ∈ goodActive S t Δ g) :
    defectDegree S y ≤ Δ := by
  obtain ⟨_, _, _, hgl⟩ := mem_filter.mp hy
  exact hgl.low_defect

/-- Self-supply of `goodActive`: every low-defect point in the witness window
`[a, a + t)` is itself in `goodActive S t Δ g` and `close S t g y`, giving at
least `t / 2` neighbours inside `goodActive S t Δ g`. -/
theorem goodActive_neighbours_two (hy : y ∈ goodActive S t Δ g) :
    t ≤ 2 * ((goodActive S t Δ g).filter (close S t g y)).card := by
  obtain ⟨_, p, z, _, d, i, b, c, u, flip, hi, hj, rfl, _, ht, a, ha0, ham, hai, hia, hcount⟩ :=
    mem_filter.mp hy
  obtain ⟨s, _ns, _, inc⟩ := u.increment
  let W := (range t).filter fun k => defectDegree S (d.q (a + k)) ≤ Δ
  have canon (m) (hm0 : 0 < m) (hm1 : m + 1 < d.m) :
      Rechart.step S g (d.q m) = |s| := by
    rw [u.canonical m hm0 hm1, inc m hm1, add_sub_cancel_left]
  have hcard : W.card ≤ ((goodActive S t Δ g).filter (close S t g (d.q i))).card := by
    apply card_le_card_of_injOn (fun k => d.q (a + k))
    · intro k hk
      obtain ⟨hkr, hkdeg⟩ := mem_filter.mp hk
      have hkt : k < t := mem_range.mp hkr
      have h0 : 0 < a + k := by omega
      have h1 : a + k + 1 < d.m := by omega
      have hli : i ≤ a + k + t := by omega
      have hri : a + k ≤ i + t := by omega
      have hgw : GoodWindow S t Δ d (a + k) :=
        ⟨a, ha0, ham, by omega, by omega, hcount⟩
      have hgl : GoodLive S t Δ g p (d.q (a + k)) (d.r (a + k)) :=
        ⟨hkdeg, d, a + k, b, c, u, flip, h0, h1, rfl, rfl, ht, hgw⟩
      have hk1 := u.first (a + k) (by omega)
      have hv1 := u.first i (by omega)
      refine mem_filter.mpr ⟨hgl.mem, hv1.1, hk1.1, hk1.2.trans hv1.2.symm,
        (canon _ h0 h1).trans (canon i hi hj).symm, ?_⟩
      rw [canon i hi hj, offset inc i (by omega), offset inc (a + k) (by omega)]
      rcases le_total 0 s with pos | neg
      · refine ⟨a + k + t - i, by omega, ?_⟩
        rw [abs_of_nonneg pos, Nat.cast_sub hli, Nat.cast_add (a + k) t]
        ring
      · refine ⟨i + t - (a + k), by omega, ?_⟩
        rw [abs_of_nonpos neg, Nat.cast_sub hri, Nat.cast_add i t]
        ring
    · intro k₁ hk₁ k₂ hk₂ eq
      have h1 : k₁ < t := mem_range.mp (mem_filter.mp hk₁).1
      have h2 : k₂ < t := mem_range.mp (mem_filter.mp hk₂).1
      have he : a + k₁ = a + k₂ :=
        by_contra fun n => u.valid.q_ne (by omega) (by omega) n eq
      exact Nat.add_left_cancel he
  exact hcount.trans (Nat.mul_le_mul_left 2 hcard)

theorem goodActive_neighbours (hy : y ∈ goodActive S t Δ g) :
    (t + 1) / 2 ≤ ((goodActive S t Δ g).filter (close S t g y)).card := by
  have h := goodActive_neighbours_two hy
  omega

/-- Any finite point in a pole chart `Pole S O g` is distinct from the pole `O`. -/
theorem Pole.ne_lift (h : Pole S O g) (hx : g.good x) : O ≠ lift x := by
  intro he
  obtain ⟨s, ns, hs⟩ := h.scale
  have hz : dot g.c g.infinity = 0 := by
    rw [inf_eq]
    simp only [dot, joinRow]
    ring
  rw [hs, he, dt, ds, dt, de] at hz
  exact mul_ne_zero ns hx hz

/-- An `Upright` run of length `≥ t + 3` in a pole chart `Pole S O g` already
places every `d.q i` into `reach S t O`, without requiring `A ∈ axes S`. -/
theorem upright_reaches (u : Rechart.Upright S g p d b c) (o : Normal O)
    (h : Pole S O g) (hi : i < d.m) (ht : t + 3 ≤ d.m) :
    d.q i ∈ reach S t O := by
  have hm := u.valid.five
  have hpu : p ≠ d.u := by
    intro e
    have h0 := (u.valid.central 0 (by omega)).swap_last
    have h1 := (u.valid.plus 0 (by omega)).swap_last
    rw [← e] at h1
    exact u.valid.q_ne (by omega) (by omega) (by decide : 0 ≠ 1) (h0.unique h1)
  have hq01 : d.q 0 ≠ d.q 1 := u.valid.q_ne (by omega) (by omega) (by decide : 0 ≠ 1)
  have hr01 : d.r 0 ≠ d.r 1 := u.valid.r_ne (by omega) (by omega) (by decide : 0 ≠ 1)
  let LA := line p d.u
  let LB := line (d.q 0) (d.q 1)
  let LC := line (d.r 0) (d.r 1)
  have hLA : IsLine LA := ⟨p, d.u, hpu, rfl⟩
  have hLB : IsLine LB := ⟨d.q 0, d.q 1, hq01, rfl⟩
  have hLC : IsLine LC := ⟨d.r 0, d.r 1, hr01, rfl⟩
  have hOA : On O LA := by
    refine (on_iff hLA (left_mem_line _ _) (right_mem_line _ _) hpu).mpr ?_
    rw [det_cycle, det_cycle]
    exact (h.col u.pivot u.off.1).mp u.off.2.symm
  have hOB : On O LB := by
    refine (on_iff hLB (left_mem_line _ _) (right_mem_line _ _) hq01).mpr ?_
    rw [det_cycle, det_cycle]
    exact (h.col (u.first 0 (by omega)).1 (u.first 1 (by omega)).1).mp
      ((u.first 0 (by omega)).2.trans (u.first 1 (by omega)).2.symm)
  have hOC : On O LC := by
    refine (on_iff hLC (left_mem_line _ _) (right_mem_line _ _) hr01).mpr ?_
    rw [det_cycle, det_cycle]
    exact (h.col (u.second 0 (by omega)).1 (u.second 1 (by omega)).1).mp
      ((u.second 0 (by omega)).2.trans (u.second 1 (by omega)).2.symm)
  have memA : ∀ q, g.good q → ((g.image q).1 = (g.image p).1 ↔ q ∈ LA) := by
    intro q gq
    rw [eq_comm, h.col u.pivot gq, through hLA o hOA (left_mem_line _ _) (h.ne_lift u.pivot)]
  have memB : ∀ q, g.good q → ((g.image q).1 = b ↔ q ∈ LB) := by
    intro q gq
    rw [← (u.first 0 (by omega)).2, eq_comm, h.col (u.first 0 (by omega)).1 gq,
      through hLB o hOB (left_mem_line _ _) (h.ne_lift (u.first 0 (by omega)).1)]
  have memC : ∀ q, g.good q → ((g.image q).1 = c ↔ q ∈ LC) := by
    intro q gq
    rw [← (u.second 0 (by omega)).2, eq_comm, h.col (u.second 0 (by omega)).1 gq,
      through hLC o hOC (left_mem_line _ _) (h.ne_lift (u.second 0 (by omega)).1)]
  have hqB (j) (hj : j < d.m) : d.q j ∈ LB := (memB _ (u.first j hj).1).mp (u.first j hj).2
  have hrC (j) (hj : j < d.m) : d.r j ∈ LC := (memC _ (u.second j hj).1).mp (u.second j hj).2
  have hpB : p ∉ LB := fun hp => u.ab ((memB p u.pivot).mpr hp).symm
  have hqA (j) (hj : j < d.m) : d.q j ∉ LA :=
    fun hq => u.ab ((u.first j hj).2.symm.trans ((memA _ (u.first j hj).1).mpr hq))
  have hqC (j) (hj : j < d.m) : d.q j ∉ LC :=
    fun hq => u.bc ((u.first j hj).2.symm.trans ((memC _ (u.first j hj).1).mpr hq))
  have hAB : LA ≠ LB := fun e => hpB (e ▸ left_mem_line p d.u)
  have hBC : LB ≠ LC := fun e => hqC 0 (by omega) (e ▸ hqB 0 (by omega))
  have hBcard : 5 ≤ (pointsOn S LB).card := by
    apply hm.trans
    rw [← card_range d.m]
    apply card_le_card_of_injOn d.q
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_pointsOn.mpr ⟨(u.valid.central j hj').q_mem, hqB j hj'⟩
    · intro j hj k hk eq
      exact by_contra fun ne => u.valid.q_ne (mem_range.mp hj) (mem_range.mp hk) ne eq
  have hBax : LB ∈ axes S :=
    mem_filter.mpr ⟨mem_lines.mpr ⟨hLB, by omega⟩, hBcard⟩
  have harc (j) (hj : j + 1 < d.m) : Arc S LB (d.q j) (d.q (j + 1)) :=
    arc_of_base hLB hpB (hqB j (by omega)) (hqB (j + 1) hj)
      (u.valid.q_ne (by omega) hj (by omega))
      (u.valid.central j (by omega)) (u.valid.central (j + 1) hj) (u.traced j hj).2
  have hmarks (j) (hj : j + 3 < d.m) : paid S LB (d.q j) O := by
    have f (k) (hk : k + 1 < d.m) :=
      step_rel hLC (hrC k (by omega)) (u.valid.central k (by omega)) (u.valid.plus k hk)
    have diag (R) := rel_diag (O := R) (C := LC) hLA (left_mem_line _ _) (right_mem_line _ _) hpu
    have off : rel p d.u LC (lift (d.q (j + 1))) (lift (d.q (j + 1))) ≠ 0 := by
      intro e
      rcases (diag _).mp e with hc' | ha'
      · exact hqC (j + 1) (by omega) ((rm hLC).mp hc')
      · exact hqA (j + 1) (by omega) ((rm hLA).mp ha')
    obtain ⟨P', np', bp', cp'⟩ := meet hLB hLC hBC
    obtain ⟨Q', nq', aq', bq'⟩ := meet hLA hLB hAB
    refine ⟨d.q (j + 1), d.q (j + 2), d.q (j + 3), rel p d.u LC,
      ⟨hLB, ⟨hqB j (by omega), hqB (j + 1) (by omega), hqB (j + 2) (by omega), hqB (j + 3) hj⟩, ?_⟩,
      harc j (by omega), harc (j + 1) (by omega), harc (j + 2) hj,
      bil _ _ _, ⟨f j (by omega), f (j + 1) (by omega), f (j + 2) hj, off⟩,
      o, hOB, (diag O).mpr (.inl hOC), P', Q', ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply u.valid.q_ne <;> omega
    · intro R nr br he
      exact ((diag _).mp he).imp
        (fun cr => single hLB hLC hBC nr np' br cr bp' cp')
        (fun ar => single hLA hLB hAB nr nq' ar br aq' bq')
  refine mem_biUnion.mpr ⟨LB, mem_filter.mpr ⟨hBax, ?_⟩,
    mem_pointsOn.mpr ⟨(u.valid.central i hi).q_mem, hqB i hi⟩⟩
  unfold marked
  rw [← card_range t]
  apply card_le_card_of_injOn d.q
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_pointsOn.mpr ⟨(u.valid.central j (by omega)).q_mem,
      hqB j (by omega)⟩, hmarks j (by omega)⟩
  · intro j hj k hk eq
    exact by_contra fun ne =>
      u.valid.q_ne (by have := mem_range.mp hj; omega) (by have := mem_range.mp hk; omega) ne eq

theorem active_subset_reach (o : Normal O) (h : Pole S O g) :
    active S t g ⊆ reach S t O := by
  intro y hy
  obtain ⟨_, p, z, d, i, b, c, u, _, _, hj, rfl, _, ht⟩ := mem_filter.mp hy
  exact upright_reaches u o h (by omega) ht

theorem goodActive_subset_reach (o : Normal O) (h : Pole S O g) :
    goodActive S t Δ g ⊆ reach S t O :=
  (goodActive_subset_active S t Δ g).trans (active_subset_reach o h)

theorem goodActive_sum_bound (M : Finset Homogeneous) (G : Homogeneous → Rechart)
    (hM : ∀ O ∈ M, Normal O ∧ Pole S O (G O)) :
    t * (∑ O ∈ M, (goodActive S t Δ (G O)).card) ≤ 16 * defects S := by
  have hle : (∑ O ∈ M, (goodActive S t Δ (G O)).card) ≤ ∑ O ∈ M, (reach S t O).card :=
    sum_le_sum fun O hO => card_le_card (goodActive_subset_reach (hM O hO).1 (hM O hO).2)
  exact (Nat.mul_le_mul_left t hle).trans (reach_bound M S t)

#print axioms GoodLive.live
#print axioms GoodLive.mem
#print axioms GoodLive.of_sync
#print axioms goodActive_subset_active
#print axioms goodActive_low_defect
#print axioms goodActive_neighbours_two
#print axioms goodActive_neighbours
#print axioms active_subset_reach
#print axioms goodActive_subset_reach
#print axioms goodActive_sum_bound

end Orchard.RealRows.TheoremC.Pencil
