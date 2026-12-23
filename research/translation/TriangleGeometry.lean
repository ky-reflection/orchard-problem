import research.translation.PCharge

/-!
# Non-Concurrent Weighted Triangle Geometry

Pair-ticket pools, forward and backward endpoint tickets on runs, projective
concurrency dichotomy, weighted-triangle pair counting, and the global join-line
active-overlap bound.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat
  det_repeat_right det_repeat_outer)

variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

/-! ## Section 1: Projective Triangle Concurrency and Frame Symmetries -/

/-- Two distinct normalized projective points lie on at most one affine line. -/
theorem axis_unique_of_ne (hA : IsLine A) (hB : IsLine B)
    (ho : Normal O) (hp : Normal P) (hne : O ≠ P)
    (oa : On O A) (ob : On O B) (pa : On P A) (pb : On P B) : A = B := by
  by_contra hAB
  exact hne (single hA hB hAB ho hp oa ob pa pb)

/-- For three pairwise distinct affine lines and their normalized pairwise
intersections `O = A ∩ B`, `P = B ∩ C`, `Q = C ∩ A`, equality of any two
vertices is equivalent to concurrency and to projective collinearity. -/
theorem concurrency_iff (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (ho : Normal O) (hp : Normal P) (hq : Normal Q)
    (oa : On O A) (ob : On O B) (pb : On P B) (pc : On P C) (qc : On Q C) (qa : On Q A) :
    (O = P ↔ O = P ∧ P = Q ∧ Q = O) ∧
    (O = P ↔ On O C) ∧
    (O = P ↔ det O P Q = 0) := by
  have h1 : O = P → On O C := fun h => h ▸ pc
  have h2 : On O C → O = P := fun oc => single hB hC hBC ho hp ob oc pb pc
  have h3 : O = P → P = Q := fun h => by
    have oc : On O C := h ▸ pc
    rw [← h]
    exact single hC hA hCA ho hq oc oa qc qa
  have h4 : O = P → Q = O := fun h => (h.trans (h3 h)).symm
  refine ⟨⟨fun h => ⟨h, h3 h, h4 h⟩, fun h => h.1⟩, ⟨h1, h2⟩, ⟨fun h => ?_, fun hd => ?_⟩⟩
  · subst P
    exact det_repeat O Q
  · by_contra hne
    have indOP : Independent O P := ProjectiveCubic.independent_of_ne ho hp hne
    have qb : On Q B := vanishes indOP ob pb hd
    have hPQ : P = Q := single hB hC hBC hp hq pb pc qb qc
    exact hne (single hA hB hAB ho hp oa ob (hPQ ▸ qa) pb)

/-- If `O ≠ P` for the pairwise intersections of three distinct affine lines,
then `O, P, Q` are pairwise distinct and non-collinear in the projective plane
(including when one intersection is an ideal point). -/
theorem nonconcurrent_triangle (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (ho : Normal O) (hp : Normal P) (hq : Normal Q)
    (oa : On O A) (ob : On O B) (pb : On P B) (pc : On P C) (qc : On Q C) (qa : On Q A)
    (hne : O ≠ P) :
    O ≠ P ∧ P ≠ Q ∧ Q ≠ O ∧ det O P Q ≠ 0 := by
  have hc := concurrency_iff hA hB hC hAB hBC hCA ho hp hq oa ob pb pc qc qa
  refine ⟨hne, ?_, ?_, fun hd => hne (hc.2.2.mpr hd)⟩
  · intro hPQ
    exact hne (single hA hB hAB ho hp oa ob (hPQ ▸ qa) pb)
  · intro hQO
    exact hne (hc.2.1.mpr (hQO ▸ qc))

theorem frame_rot (fr : Sync.Frame S x y z A B C) : Sync.Frame S y z x B C A :=
  ⟨fr.2.1, fr.2.2.1, fr.1, fr.2.2.2.2.1, fr.2.2.2.2.2, fr.2.2.2.1⟩

theorem frame_swap_xy (fr : Sync.Frame S x y z A B C) : Sync.Frame S y x z B A C :=
  ⟨fr.2.1.swap, fr.1.swap, fr.2.2.1.swap, fr.2.2.2.1.symm, fr.2.2.2.2.2.symm, fr.2.2.2.2.1.symm⟩

theorem frame_swap_yz (fr : Sync.Frame S x y z A B C) : Sync.Frame S x z y A C B :=
  ⟨fr.1.swap, fr.2.2.1.swap, fr.2.1.swap, fr.2.2.2.2.2.symm, fr.2.2.2.2.1.symm, fr.2.2.2.1.symm⟩

/-! ## Section 2: Forward and Backward Tickets on a Run -/

section CoreTickets
variable {d : Run} {i : ℕ}

private theorem run_p_ne_u (hv : d.Valid S p) : p ≠ d.u := by
  have hm := hv.five
  intro e
  have a := (hv.central 0 (by omega)).swap_last
  have b := (hv.plus 0 (by omega)).swap_last
  rw [← e] at b
  exact hv.q_ne (by omega) (by omega) (by decide : 0 ≠ 1) (a.unique b)

private theorem run_p_ne_v (hv : d.Valid S p) : p ≠ d.v := by
  have hm := hv.five
  intro e
  have a := (hv.central 1 (by omega)).swap_last
  have b := hv.minus 0 (by omega)
  rw [← e] at b
  exact hv.q_ne (by omega) (by omega) (by decide : 1 ≠ 0) (a.unique b)

private theorem run_arc (hb : IsLine B) (hpB : p ∉ B) (hv : d.Valid S p) (htr : d.Traced S p)
    (hcols : ∀ j, j < d.m → d.q j ∈ B ∧ d.r j ∈ C) (hi : i + 1 < d.m) :
    Arc S B (d.q i) (d.q (i + 1)) :=
  arc_of_base hb hpB (hcols i (by omega)).1 (hcols _ hi).1
    (hv.q_ne (by omega) hi (by omega)) (hv.central _ (by omega))
    (hv.central _ hi) (htr i hi).2

private theorem ticket_fwd_core (ha : IsLine A) (hb : IsLine B) (hc : IsLine C)
    (hab : A ≠ B) (hbc : B ≠ C) (hp : p ∈ A) (hu : d.u ∈ A) (hpB : p ∉ B)
    (hv : d.Valid S p) (htr : d.Traced S p)
    (hcols : ∀ j, j < d.m → d.q j ∈ B ∧ d.r j ∈ C)
    (hqA : ∀ j, j < d.m → d.q j ∉ A) (hqC : ∀ j, j < d.m → d.q j ∉ C)
    (hi : i + 3 < d.m) (ho : Normal O) (hOB : On O B) (hOAC : On O C ∨ On O A) :
    Ticket S B (d.q i) (d.q (i + 1)) O := by
  have hne : p ≠ d.u := run_p_ne_u hv
  have f (j) (hj : j + 1 < d.m) := step_rel hc (hcols j (by omega)).2
    (hv.central j (by omega)) (hv.plus j hj)
  have diag (R) := rel_diag (O := R) (C := C) ha hp hu hne
  have off : rel p d.u C (lift (d.q (i + 1))) (lift (d.q (i + 1))) ≠ 0 := by
    intro e
    rcases (diag _).mp e with c | a
    · exact hqC (i + 1) (by omega) ((rm hc).mp c)
    · exact hqA (i + 1) (by omega) ((rm ha).mp a)
  obtain ⟨P, np, bp, cp⟩ := meet hb hc hbc
  obtain ⟨Q, nq, aq, bq⟩ := meet ha hb hab
  refine ⟨d.q (i + 2), d.q (i + 3), rel p d.u C,
    ⟨hb, ⟨(hcols _ (by omega)).1, (hcols _ (by omega)).1,
      (hcols _ (by omega)).1, (hcols _ hi).1⟩, ?_⟩,
    run_arc hb hpB hv htr hcols (by omega),
    run_arc hb hpB hv htr hcols (by omega),
    run_arc hb hpB hv htr hcols hi,
    bil _ _ _, ⟨f i (by omega), f (i + 1) (by omega), f (i + 2) hi, off⟩,
    ho, hOB, (diag O).mpr hOAC, P, Q, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply hv.q_ne <;> omega
  · intro R nr br he
    exact ((diag _).mp he).imp
      (fun cr => single hb hc hbc nr np br cr bp cp)
      (fun ar => single ha hb hab nr nq ar br aq bq)

private theorem ticket_rev_core (ha : IsLine A) (hb : IsLine B) (hc : IsLine C)
    (hab : A ≠ B) (hbc : B ≠ C) (hp : p ∈ A) (hv_mem : d.v ∈ A) (hpB : p ∉ B)
    (hv : d.Valid S p) (htr : d.Traced S p)
    (hcols : ∀ j, j < d.m → d.q j ∈ B ∧ d.r j ∈ C)
    (hqA : ∀ j, j < d.m → d.q j ∉ A) (hqC : ∀ j, j < d.m → d.q j ∉ C)
    (h3 : 3 ≤ i) (hi : i < d.m) (ho : Normal O) (hOB : On O B) (hOAC : On O C ∨ On O A) :
    Ticket S B (d.q i) (d.q (i - 1)) O := by
  have hne : p ≠ d.v := run_p_ne_v hv
  have f (j) (hj : j + 1 < d.m) : rel p d.v C (lift (d.q (j + 1))) (lift (d.q j)) = 0 :=
    step_rel hc (hcols (j + 1) hj).2 (hv.central (j + 1) hj) (hv.minus j hj).swap_last
  have diag (R) := rel_diag (O := R) (C := C) ha hp hv_mem hne
  have off : rel p d.v C (lift (d.q (i - 1))) (lift (d.q (i - 1))) ≠ 0 := by
    intro e
    rcases (diag _).mp e with c | a
    · exact hqC (i - 1) (by omega) ((rm hc).mp c)
    · exact hqA (i - 1) (by omega) ((rm ha).mp a)
  obtain ⟨P, np, bp, cp⟩ := meet hb hc hbc
  obtain ⟨Q, nq, aq, bq⟩ := meet ha hb hab
  have e1 : (i - 1) + 1 = i := by omega
  have e2 : (i - 2) + 1 = i - 1 := by omega
  have e3 : (i - 3) + 1 = i - 2 := by omega
  have a1 : Arc S B (d.q i) (d.q (i - 1)) := by
    have h := (run_arc hb hpB hv htr hcols (i := i - 1) (by omega)).symm
    rwa [e1] at h
  have a2 : Arc S B (d.q (i - 1)) (d.q (i - 2)) := by
    have h := (run_arc hb hpB hv htr hcols (i := i - 2) (by omega)).symm
    rwa [e2] at h
  have a3 : Arc S B (d.q (i - 2)) (d.q (i - 3)) := by
    have h := (run_arc hb hpB hv htr hcols (i := i - 3) (by omega)).symm
    rwa [e3] at h
  have f1 : rel p d.v C (lift (d.q i)) (lift (d.q (i - 1))) = 0 := by
    have h := f (i - 1) (by omega)
    rwa [e1] at h
  have f2 : rel p d.v C (lift (d.q (i - 1))) (lift (d.q (i - 2))) = 0 := by
    have h := f (i - 2) (by omega)
    rwa [e2] at h
  have f3 : rel p d.v C (lift (d.q (i - 2))) (lift (d.q (i - 3))) = 0 := by
    have h := f (i - 3) (by omega)
    rwa [e3] at h
  refine ⟨d.q (i - 2), d.q (i - 3), rel p d.v C,
    ⟨hb, ⟨(hcols _ (by omega)).1, (hcols _ (by omega)).1,
      (hcols _ (by omega)).1, (hcols _ (by omega)).1⟩, ?_⟩,
    a1, a2, a3, bil _ _ _, ⟨f1, f2, f3, off⟩,
    ho, hOB, (diag O).mpr hOAC, P, Q, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply hv.q_ne <;> omega
  · intro R nr br he
    exact ((diag _).mp he).imp
      (fun cr => single hb hc hbc nr np br cr bp cp)
      (fun ar => single ha hb hab nr nq ar br aq bq)

end CoreTickets

namespace Walk
variable {d : Run} {i : ℕ} (h : Walk S A B C p d)
include h

theorem q_not_mem_A (hj : i < d.m) : d.q i ∉ A :=
  (h.valid.central i hj).avoids (ax h.a) (rich h.a) h.pivot

theorem q_not_mem_C (hj : i < d.m) : d.q i ∉ C :=
  (h.valid.central i hj).swap.swap_last.swap.avoids (ax h.c) (rich h.c) (h.cols i hj).2

theorem distinct_v : p ≠ d.v := run_p_ne_v h.valid

/-- Explicit forward directed ticket along a walk when `i + 3 < d.m`. -/
theorem ticket_fwd (hi : i + 3 < d.m) (o : Normal O) (u : On O B) (v : On O C ∨ On O A) :
    Ticket S B (d.q i) (d.q (i + 1)) O :=
  ticket_fwd_core (ax h.a) (ax h.b) (ax h.c) h.ab h.bc h.pivot h.off h.off_src
    h.valid h.traced h.cols (fun _ hj => h.q_not_mem_A hj) (fun _ hj => h.q_not_mem_C hj)
    hi o u v

/-- Explicit backward directed ticket along a walk when `3 ≤ i < d.m` and `d.v ∈ A`. -/
theorem ticket_rev (off_v : d.v ∈ A) (h3 : 3 ≤ i) (hi : i < d.m)
    (o : Normal O) (u : On O B) (v : On O C ∨ On O A) :
    Ticket S B (d.q i) (d.q (i - 1)) O :=
  ticket_rev_core (ax h.a) (ax h.b) (ax h.c) h.ab h.bc h.pivot off_v h.off_src
    h.valid h.traced h.cols (fun _ hj => h.q_not_mem_A hj) (fun _ hj => h.q_not_mem_C hj)
    h3 hi o u v

theorem marks_rev (off_v : d.v ∈ A) (h3 : 3 ≤ i) (hi : i < d.m)
    (o : Normal O) (u : On O B) (v : On O C ∨ On O A) :
    paid S B (d.q i) O :=
  ⟨d.q (i - 1), h.ticket_rev off_v h3 hi o u v⟩

/-- For any run of length `d.m ≥ 6` with `d.v ∈ A`, every index `i < d.m`
(including endpoints) receives a ticket along `B`. -/
theorem marks_both (off_v : d.v ∈ A) (hm : 6 ≤ d.m) (hi : i < d.m)
    (o : Normal O) (u : On O B) (v : On O C ∨ On O A) :
    paid S B (d.q i) O := by
  by_cases h3 : 3 ≤ i
  · exact h.marks_rev off_v h3 hi o u v
  · exact h.marks (by omega) o u v

end Walk

/-! ## Section 3: Pair-Ticket Pools and the Global Square-Sum Budget -/

/-- A point `x` on axis `A` pays simultaneously for the distinct centers `O` and `P`
via a single directed arc `(x, y)`. -/
def pairTicket (S : Finset Point) (A : Set Point) (x : Point) (O P : Homogeneous) : Prop :=
  O ≠ P ∧ ∃ y, Ticket S A x y O ∧ Ticket S A x y P

/-- Points of `S` on axis `A` that simultaneously pay for `(O, P)` via one arc. -/
def paidPair (S : Finset Point) (A : Set Point) (O P : Homogeneous) : Finset Point :=
  (pointsOn S A).filter fun x => pairTicket S A x O P

/-- The canonical pair-ticket pool for `(O, P)` across all rich axes of `S`.
For distinct `O, P`, at most one axis in `axes S` contributes nonempty `paidPair`. -/
def pairPool (S : Finset Point) (O P : Homogeneous) : Finset Point :=
  (axes S).biUnion fun A => paidPair S A O P

/-- Thresholded pair-pool weight for weighted triangle counting. -/
def pairWeight (S : Finset Point) (t : ℕ) (O P : Homogeneous) : ℕ :=
  if t ≤ (pairPool S O P).card then (pairPool S O P).card else 0

theorem pairTicket_symm : pairTicket S A x O P ↔ pairTicket S A x P O := by
  unfold pairTicket
  constructor <;> rintro ⟨hne, y, h1, h2⟩ <;> exact ⟨hne.symm, y, h2, h1⟩

theorem pairTicket_self : ¬ pairTicket S A x O O := fun h => h.1 rfl

theorem paidPair_symm (S : Finset Point) (A : Set Point) (O P : Homogeneous) :
    paidPair S A O P = paidPair S A P O := by
  ext x
  simp only [paidPair, mem_filter, pairTicket_symm]

theorem paidPair_self (S : Finset Point) (A : Set Point) (O : Homogeneous) :
    paidPair S A O O = ∅ := by
  ext x
  simp [paidPair, pairTicket_self]

theorem paidPair_subset_pointsOn (S : Finset Point) (A : Set Point) (O P : Homogeneous) :
    paidPair S A O P ⊆ pointsOn S A :=
  filter_subset _ _

theorem paidPair_subset (S : Finset Point) (A : Set Point) (O P : Homogeneous) :
    paidPair S A O P ⊆ S :=
  (paidPair_subset_pointsOn S A O P).trans (filter_subset _ _)

theorem pairPool_symm (S : Finset Point) (O P : Homogeneous) :
    pairPool S O P = pairPool S P O := by
  unfold pairPool
  congr 1
  funext A
  exact paidPair_symm S A O P

theorem pairPool_self (S : Finset Point) (O : Homogeneous) :
    pairPool S O O = ∅ := by
  ext x
  simp [pairPool, paidPair_self]

theorem pairPool_subset (S : Finset Point) (O P : Homogeneous) :
    pairPool S O P ⊆ S := by
  intro x hx
  obtain ⟨A, _, hxA⟩ := mem_biUnion.mp hx
  exact paidPair_subset S A O P hxA

theorem paidPair_data (hx : x ∈ paidPair S A O P) :
    O ≠ P ∧ Normal O ∧ Normal P ∧ On O A ∧ On P A := by
  obtain ⟨_, hne, y, tO, tP⟩ := mem_filter.mp hx
  obtain ⟨_, _, _, _, _, _, _, _, _, no, oa, _⟩ := tO
  obtain ⟨_, _, _, _, _, _, _, _, _, np, pa, _⟩ := tP
  exact ⟨hne, no, np, oa, pa⟩

theorem paidPair_axis_unique (hA : A ∈ axes S) (hB : B ∈ axes S)
    (hneA : (paidPair S A O P).Nonempty) (hneB : (paidPair S B O P).Nonempty) :
    A = B := by
  obtain ⟨x₁, hx₁⟩ := hneA
  obtain ⟨x₂, hx₂⟩ := hneB
  obtain ⟨hne, no, np, oa, pa⟩ := paidPair_data hx₁
  obtain ⟨_, _, _, ob, pb⟩ := paidPair_data hx₂
  exact axis_unique_of_ne (ax hA) (ax hB) no np hne oa ob pa pb

theorem paidPair_eq_empty_of_ne_axis (hA : A ∈ axes S) (hB : B ∈ axes S) (hAB : A ≠ B)
    (ho : Normal O) (hp : Normal P) (hne : O ≠ P) (oa : On O A) (pa : On P A) :
    paidPair S B O P = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, _, _, ob, pb⟩ := paidPair_data hx
  exact hAB (axis_unique_of_ne (ax hA) (ax hB) ho hp hne oa ob pa pb)

theorem pairPool_eq_paidPair_of_nonempty (hA : A ∈ axes S)
    (hne : (paidPair S A O P).Nonempty) :
    pairPool S O P = paidPair S A O P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    rwa [paidPair_axis_unique hB hA ⟨x, hxB⟩ hne] at hxB
  · intro x hx
    exact mem_biUnion.mpr ⟨A, hA, hx⟩

theorem pairPool_eq_paidPair_of_on (hA : A ∈ axes S)
    (ho : Normal O) (hp : Normal P) (hne : O ≠ P) (oa : On O A) (pa : On P A) :
    pairPool S O P = paidPair S A O P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    by_cases hAB : A = B
    · exact hAB ▸ hxB
    · exfalso
      have he := paidPair_eq_empty_of_ne_axis hA hB hAB ho hp hne oa pa
      rw [he] at hxB
      exact notMem_empty x hxB
  · intro x hx
    exact mem_biUnion.mpr ⟨A, hA, hx⟩

theorem pairPool_card_eq_sum (S : Finset Point) (O P : Homogeneous) :
    (pairPool S O P).card = ∑ A ∈ axes S, (paidPair S A O P).card := by
  by_cases h : ∃ A ∈ axes S, (paidPair S A O P).Nonempty
  · obtain ⟨A, hA, hne⟩ := h
    rw [pairPool_eq_paidPair_of_nonempty hA hne]
    symm
    refine sum_eq_single A (fun B hB hBA => ?_) (fun hA' => (hA' hA).elim)
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    exact hBA (paidPair_axis_unique hB hA ⟨x, hx⟩ hne)
  · have hempty : ∀ A ∈ axes S, paidPair S A O P = ∅ := fun A hA =>
      not_nonempty_iff_eq_empty.mp fun hne => h ⟨A, hA, hne⟩
    have hp : pairPool S O P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      rw [hempty A hA] at hxA
      exact notMem_empty x hxA
    rw [hp, card_empty]
    symm
    exact sum_eq_zero fun A hA => by rw [hempty A hA, card_empty]

theorem pairPool_card_sq_eq_sum (S : Finset Point) (O P : Homogeneous) :
    (pairPool S O P).card ^ 2 = ∑ A ∈ axes S, (paidPair S A O P).card ^ 2 := by
  by_cases h : ∃ A ∈ axes S, (paidPair S A O P).Nonempty
  · obtain ⟨A, hA, hne⟩ := h
    rw [pairPool_eq_paidPair_of_nonempty hA hne]
    symm
    refine sum_eq_single A (fun B hB hBA => ?_) (fun hA' => (hA' hA).elim)
    have he : paidPair S B O P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact hBA (paidPair_axis_unique hB hA ⟨x, hx⟩ hne)
    simp [he]
  · have hempty : ∀ A ∈ axes S, paidPair S A O P = ∅ := fun A hA =>
      not_nonempty_iff_eq_empty.mp fun hne => h ⟨A, hA, hne⟩
    have hp : pairPool S O P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      rw [hempty A hA] at hxA
      exact notMem_empty x hxA
    rw [hp, card_empty, zero_pow (by decide : 2 ≠ 0)]
    symm
    exact sum_eq_zero fun A hA => by simp [hempty A hA]

/-- At a fixed point `x` on a line `A`, at most 4 ordered distinct pairs `(O, P)`
in `M × M` can be paid simultaneously by a common arc `(x, y)` (at most 2 arcs
`y` times at most 2 orderings of `{O, P}`). -/
theorem pairTicket_card_le_four (M : Finset Homogeneous) (S : Finset Point)
    (ha : IsLine A) (x : Point) :
    ((M ×ˢ M).filter fun p => pairTicket S A x p.1 p.2).card ≤ 4 := by
  let T := (pointsOn S A).filter (Arc S A x)
  let f : Point → Finset (Homogeneous × Homogeneous) :=
    fun y => (M.filter (Ticket S A x y)).offDiag
  have hsub : ((M ×ˢ M).filter fun p => pairTicket S A x p.1 p.2) ⊆ T.biUnion f := by
    intro ⟨O, P⟩ hp
    obtain ⟨hmem, hne, y, tO, tP⟩ := mem_filter.mp hp
    obtain ⟨hO, hP⟩ := mem_product.mp hmem
    obtain ⟨_, _, _, _, hy, _⟩ := id tO
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy.right, hy⟩,
      mem_offDiag.mpr ⟨mem_filter.mpr ⟨hO, tO⟩, mem_filter.mpr ⟨hP, tP⟩, hne⟩⟩
  have hle : ∀ y ∈ T, (f y).card ≤ 2 := by
    intro y _
    have hc : (M.filter (Ticket S A x y)).card ≤ 2 := tickets M S A x y
    dsimp only [f]
    rw [offDiag_card, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul hc (show (M.filter (Ticket S A x y)).card - 1 ≤ 1 by omega)
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T (fun y => (f y).card) 2 hle).trans
      (Nat.mul_le_mul_right 2 (arc_bound ha S x))))

/-- On any fixed rich axis `A`, the sum of `|paidPair S A O P|` over all ordered
pairs `(O, P) ∈ M × M` is at most `4 * |S ∩ A|`. -/
theorem paidPair_sum_le (M : Finset Homogeneous) (S : Finset Point) (hA : A ∈ axes S) :
    ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card ≤ 4 * (pointsOn S A).card := by
  have hswap : ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card =
      ∑ x ∈ pointsOn S A, ((M ×ˢ M).filter fun p => pairTicket S A x p.1 p.2).card := by
    rw [← sum_product']
    simp only [paidPair, card_filter]
    rw [sum_comm]
  rw [hswap, mul_comm]
  exact sum_le_card_nsmul _ _ 4 fun x _ => pairTicket_card_le_four M S (ax hA) x

/-- Equivalent axis-restricted form for normalized center sets `M`. -/
theorem pairPool_on_axis_sum_le (M : Finset Homogeneous) (hM : ∀ O ∈ M, Normal O)
    (S : Finset Point) (hB : B ∈ axes S) :
    ∑ O ∈ M, ∑ P ∈ M, (if On O B ∧ On P B ∧ O ≠ P then (pairPool S O P).card else 0) ≤
      4 * (pointsOn S B).card := by
  have heq : ∑ O ∈ M, ∑ P ∈ M, (if On O B ∧ On P B ∧ O ≠ P then (pairPool S O P).card else 0) =
      ∑ O ∈ M, ∑ P ∈ M, (paidPair S B O P).card := by
    refine sum_congr rfl fun O hO => sum_congr rfl fun P hP => ?_
    by_cases h : On O B ∧ On P B ∧ O ≠ P
    · rw [ite_eq_left h, pairPool_eq_paidPair_of_on hB (hM O hO) (hM P hP) h.2.2 h.1 h.2.1]
    · rw [ite_eq_right h]
      symm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hne, _, _, ob, pb⟩ := paidPair_data hx
      exact h ⟨ob, pb, hne⟩
  rw [heq]
  exact paidPair_sum_le M S hB

theorem axes_pairs_le_two_defects (S : Finset Point) :
    ∑ A ∈ axes S, (pointsOn S A).card * ((pointsOn S A).card - 1) ≤ 2 * defects S := by
  rw [← card_linePairs S (L := axes S) (fun _ h => (mem_lines.mp (mem_filter.mp h).1).1),
    ← card_defectPairs]
  apply card_le_card
  intro e he
  obtain ⟨h, k, n, m⟩ := mem_linePairs.mp he
  exact mem_defectPairs.mpr ⟨h, k, n,
    ne_of_gt ((show 3 < 5 by decide).trans_le (mem_filter.mp m).2)⟩

/-- Key global weight-square budget: the sum of `|pairPool S O P|^2` over all
ordered pairs `(O, P) ∈ M × M` is at most `10 * defects S` (tight constant from
`4 s^2 ≤ 5 s (s - 1)` for `s ≥ 5`). -/
theorem pairPool_sq_sum (M : Finset Homogeneous) (S : Finset Point) :
    ∑ O ∈ M, ∑ P ∈ M, (pairPool S O P).card ^ 2 ≤ 10 * defects S := by
  simp_rw [pairPool_card_sq_eq_sum]
  rw [sum_comm]
  have hcomm : ∀ O ∈ M, ∑ P ∈ M, ∑ A ∈ axes S, (paidPair S A O P).card ^ 2 =
      ∑ A ∈ axes S, ∑ P ∈ M, (paidPair S A O P).card ^ 2 := fun _ _ => sum_comm
  have h1 : (∑ O ∈ M, ∑ P ∈ M, ∑ A ∈ axes S, (paidPair S A O P).card ^ 2) =
      ∑ A ∈ axes S, ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card ^ 2 := by
    rw [sum_congr rfl hcomm, sum_comm]
  rw [sum_comm]
  rw [h1]
  have haxis : ∀ A ∈ axes S,
      ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card ^ 2 ≤
        5 * ((pointsOn S A).card * ((pointsOn S A).card - 1)) := by
    intro A hA
    let s := (pointsOn S A).card
    have hs : 5 ≤ s := (mem_filter.mp hA).2
    have hle : ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card ^ 2 ≤
        s * (∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card) := by
      rw [mul_sum]
      refine sum_le_sum fun O _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun P _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (card_le_card (paidPair_subset_pointsOn S A O P))
    have h4 : s * (∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card) ≤ s * (4 * s) :=
      Nat.mul_le_mul_left s (paidPair_sum_le M S hA)
    have h5 : s * (4 * s) ≤ 5 * (s * (s - 1)) := by
      have h45 : 4 * s ≤ 5 * (s - 1) := by omega
      calc
        s * (4 * s) ≤ s * (5 * (s - 1)) := Nat.mul_le_mul_left s h45
        _ = 5 * (s * (s - 1)) := by ring
    exact hle.trans (h4.trans h5)
  calc
    ∑ A ∈ axes S, ∑ O ∈ M, ∑ P ∈ M, (paidPair S A O P).card ^ 2
        ≤ ∑ A ∈ axes S, 5 * ((pointsOn S A).card * ((pointsOn S A).card - 1)) :=
      sum_le_sum haxis
    _ = 5 * ∑ A ∈ axes S, (pointsOn S A).card * ((pointsOn S A).card - 1) := (mul_sum _ _ _).symm
    _ ≤ 5 * (2 * defects S) := Nat.mul_le_mul_left 5 (axes_pairs_le_two_defects S)
    _ = 10 * defects S := by ring

theorem pairPool_sq_sum_le_16 (M : Finset Homogeneous) (S : Finset Point) :
    ∑ O ∈ M, ∑ P ∈ M, (pairPool S O P).card ^ 2 ≤ 16 * defects S :=
  (pairPool_sq_sum M S).trans (Nat.mul_le_mul_right _ (by decide))

theorem pairWeight_symm (S : Finset Point) (t : ℕ) (O P : Homogeneous) :
    pairWeight S t O P = pairWeight S t P O := by
  simp only [pairWeight, pairPool_symm]

theorem pairWeight_self (S : Finset Point) (t : ℕ) (O : Homogeneous) :
    pairWeight S t O O = 0 := by
  simp [pairWeight, pairPool_self]

theorem pairWeight_le_card (S : Finset Point) (t : ℕ) (O P : Homogeneous) :
    pairWeight S t O P ≤ (pairPool S O P).card := by
  unfold pairWeight
  split_ifs <;> omega

theorem pairWeight_thresh (S : Finset Point) (t : ℕ) (O P : Homogeneous) :
    t * pairWeight S t O P ≤ pairWeight S t O P ^ 2 := by
  unfold pairWeight
  split_ifs with h
  · rw [sq]
    exact Nat.mul_le_mul_right _ h
  · simp

theorem pairWeight_sq_sum (M : Finset Homogeneous) (S : Finset Point) (t : ℕ) :
    ∑ O ∈ M, ∑ P ∈ M, pairWeight S t O P ^ 2 ≤ 10 * defects S := by
  refine (sum_le_sum fun O _ => sum_le_sum fun P _ =>
    Nat.pow_le_pow_left (pairWeight_le_card S t O P) 2).trans (pairPool_sq_sum M S)

theorem pairWeight_sum (M : Finset Homogeneous) (S : Finset Point) (t : ℕ) :
    t * (∑ O ∈ M, ∑ P ∈ M, pairWeight S t O P) ≤ 10 * defects S := by
  calc
    t * (∑ O ∈ M, ∑ P ∈ M, pairWeight S t O P)
        = ∑ O ∈ M, ∑ P ∈ M, t * pairWeight S t O P := by
          simp_rw [mul_sum]
    _ ≤ ∑ O ∈ M, ∑ P ∈ M, pairWeight S t O P ^ 2 :=
      sum_le_sum fun O _ => sum_le_sum fun P _ => pairWeight_thresh S t O P
    _ ≤ 10 * defects S := pairWeight_sq_sum M S t

namespace Walk
variable {d : Run} {i : ℕ} (h : Walk S A B C p d)
include h

/-- Every point `d.q i` along a walk of length `d.m ≥ 6` (with `d.v ∈ A`) lies
in `pairPool S O P` for the distinct pair of fixed centers `O, P` on `B`. -/
theorem mem_pairPool (off_v : d.v ∈ A) (hm : 6 ≤ d.m) (hi : i < d.m)
    (ho : Normal O) (hp : Normal P) (hne : O ≠ P)
    (ob : On O B) (oac : On O C ∨ On O A) (pb : On P B) (pac : On P C ∨ On P A) :
    d.q i ∈ pairPool S O P := by
  refine mem_biUnion.mpr ⟨B, h.b, mem_filter.mpr
    ⟨mem_pointsOn.mpr ⟨(h.valid.central i hi).q_mem, (h.cols i hi).1⟩, hne, ?_⟩⟩
  by_cases h3 : 3 ≤ i
  · exact ⟨d.q (i - 1), h.ticket_rev off_v h3 hi ho ob oac, h.ticket_rev off_v h3 hi hp pb pac⟩
  · exact ⟨d.q (i + 1), h.ticket_fwd (by omega) ho ob oac, h.ticket_fwd (by omega) hp pb pac⟩

/-- The full length `d.m` lower-bounds `(pairPool S O P).card` when `6 ≤ d.m`. -/
theorem le_card_pairPool (off_v : d.v ∈ A) (hm : 6 ≤ d.m)
    (ho : Normal O) (hp : Normal P) (hne : O ≠ P)
    (ob : On O B) (oac : On O C ∨ On O A) (pb : On P B) (pac : On P C ∨ On P A) :
    d.m ≤ (pairPool S O P).card := by
  rw [← card_range d.m]
  apply card_le_card_of_injOn d.q
  · intro j hj
    exact h.mem_pairPool off_v hm (mem_range.mp hj) ho hp hne ob oac pb pac
  · intro j hj k hk eq
    exact by_contra fun ne => h.valid.q_ne (mem_range.mp hj) (mem_range.mp hk) ne eq

end Walk

/-! ## Section 4: Concurrent vs Non-Concurrent Triple Decomposition and Counting -/

/-- The triple `(x, y, z)` has a synchronized frame whose three axes concur at `O`. -/
def ConcurrentAt (S : Finset Point) (x y z : Point) (O : Homogeneous) : Prop :=
  ∃ A B C, Sync.Frame S x y z A B C ∧ Normal O ∧ On O A ∧ On O B ∧ On O C

/-- The triple `(x, y, z)` is concurrent at some center in `M`. -/
def Concurrent (S : Finset Point) (M : Finset Homogeneous) (x y z : Point) : Prop :=
  ∃ O ∈ M, ConcurrentAt S x y z O

/-- The triple `(x, y, z)` has a synchronized frame whose pairwise axis
intersections `O = A ∩ B`, `P = B ∩ C`, `Q = C ∩ A` form a non-concurrent
projective triangle. -/
def NonConcurrentAt (S : Finset Point) (x y z : Point) (O P Q : Homogeneous) : Prop :=
  ∃ A B C, Sync.Frame S x y z A B C ∧
    Normal O ∧ Normal P ∧ Normal Q ∧
    On O A ∧ On O B ∧ On P B ∧ On P C ∧ On Q C ∧ On Q A ∧
    O ≠ P

/-- Concurrent restriction of a triple relation `T`. -/
def ConcTriples (S : Finset Point) (M : Finset Homogeneous) (T : Triples) (x y z : Point) : Prop :=
  T x y z ∧ Concurrent S M x y z

/-- Ordered pairs `(x, y)` belonging to a non-concurrent triple of `T`. -/
def NonConcPair (S : Finset Point) (M : Finset Homogeneous) (T : Triples) (x y : Point) : Prop :=
  ∃ z, T x y z ∧ ¬ Concurrent S M x y z

/-- Ordered pairs `(x, y)` belonging to a triple of `T` mapped to the fixed
non-concurrent triangle `(O, P, Q)`. -/
def NonConcPairAt (S : Finset Point) (T : Triples) (O P Q : Homogeneous) (x y : Point) : Prop :=
  ∃ z, T x y z ∧ NonConcurrentAt S x y z O P Q

theorem ConcurrentAt.swap_xy (h : ConcurrentAt S x y z O) : ConcurrentAt S y x z O := by
  obtain ⟨A, B, C, fr, no, oa, ob, oc⟩ := h
  exact ⟨B, A, C, frame_swap_xy fr, no, ob, oa, oc⟩

theorem ConcurrentAt.swap_yz (h : ConcurrentAt S x y z O) : ConcurrentAt S x z y O := by
  obtain ⟨A, B, C, fr, no, oa, ob, oc⟩ := h
  exact ⟨A, C, B, frame_swap_yz fr, no, oa, oc, ob⟩

theorem Concurrent.swap_xy {M : Finset Homogeneous} (h : Concurrent S M x y z) :
    Concurrent S M y x z :=
  let ⟨O, hO, hc⟩ := h; ⟨O, hO, hc.swap_xy⟩

theorem Concurrent.swap_yz {M : Finset Homogeneous} (h : Concurrent S M x y z) :
    Concurrent S M x z y :=
  let ⟨O, hO, hc⟩ := h; ⟨O, hO, hc.swap_yz⟩

theorem ConcurrentAt.mem_of_joints {M : Finset Homogeneous} (m : joints S M)
    (h : ConcurrentAt S x y z O) : O ∈ M := by
  obtain ⟨A, B, C, fr, no, oa, ob, _⟩ := h
  obtain ⟨O', hO', oa', ob'⟩ := m.2 A (axis_in fr.1) B (axis_in fr.2.1) fr.2.2.2.1
  have eq : O = O' := single fr.1.line fr.2.1.line fr.2.2.2.1 no (m.1 O' hO') oa ob oa' ob'
  exact eq ▸ hO'

/-- Parameterized coordinated triple requiring run length at least `m` in all
three cyclic views (decoupled from the fixed `Long` exponent so Phase 7.1B can
operate at `t ~ n^{7/15}`). -/
def CoordinatedAt (S : Finset Point) (m : ℕ) (x y z : Point) :=
  ∃ (w : Sync.View S x y z) (v : Sync.View S y z x) (k : Sync.View S z x y),
    m ≤ w.d.m ∧ m ≤ v.d.m ∧ m ≤ k.d.m ∧
    ∃ a b c, Sync.Frame S x y z a b c ∧ Sync.Aligned w a b c ∧ Sync.Aligned v b c a ∧
      Sync.Aligned k c a b ∧
      ∀ l m n, Sync.Frame S x y z l m n → l = a ∧ m = b ∧ n = c

theorem coordinatedAt_of_coordinated {m : ℕ} (hc : Coordinated S x y z)
    (long : ∀ d, Long S d → m ≤ d) : CoordinatedAt S m x y z := by
  obtain ⟨w, v, k, lw, lv, lk, rest⟩ := hc
  exact ⟨w, v, k, long _ lw, long _ lv, long _ lk, rest⟩

theorem CoordinatedAt.mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (hc : CoordinatedAt S m₂ x y z) :
    CoordinatedAt S m₁ x y z := by
  obtain ⟨w, v, k, hw, hv, hk, rest⟩ := hc
  exact ⟨w, v, k, h.trans hw, h.trans hv, h.trans hk, rest⟩

theorem ConcurrentAt.unique_at {m : ℕ} (hc : CoordinatedAt S m x y z)
    (h1 : ConcurrentAt S x y z O) (h2 : ConcurrentAt S x y z P) : O = P := by
  obtain ⟨_, _, _, _, _, _, A, B, C, _, _, _, _, uniq⟩ := hc
  obtain ⟨A₁, B₁, C₁, fr₁, no, oa, ob, _⟩ := h1
  obtain ⟨A₂, B₂, C₂, fr₂, np, pa, pb, _⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ := uniq A₁ B₁ C₁ fr₁
  obtain ⟨rfl, rfl, rfl⟩ := uniq A₂ B₂ C₂ fr₂
  exact single fr₁.1.line fr₁.2.1.line fr₁.2.2.2.1 no np oa ob pa pb

theorem ConcurrentAt.unique (hc : Coordinated S x y z)
    (h1 : ConcurrentAt S x y z O) (h2 : ConcurrentAt S x y z P) : O = P :=
  h1.unique_at (coordinatedAt_of_coordinated hc fun _ _ => Nat.zero_le _) h2

/-- A concurrent `CoordinatedAt S (t + 3)` triple is immediately `Live` in all
three cyclic orientations and all three points lie in `reach S t O`. -/
theorem ConcurrentAt.live_at {t : ℕ} {g : Rechart}
    (hc : CoordinatedAt S (t + 3) x y z) (h : ConcurrentAt S x y z O)
    (hg : Pole S O g) :
    Live S t g x y z ∧ Live S t g y z x ∧ Live S t g z x y ∧
    x ∈ reach S t O ∧ y ∈ reach S t O ∧ z ∈ reach S t O := by
  obtain ⟨w, v, u, lw, lv, lu, A, B, C, fr, aw, av, au, uniq⟩ := hc
  obtain ⟨A', B', C', fr', no, oa, ob, oc⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := uniq A' B' C' fr'
  have fb := frame_rot fr
  have fc := frame_rot fb
  have rx := (walk fc au).reaches (Nat.lt_of_succ_lt u.next) lu no oa (.inl ob)
  have ry := (walk fr aw).reaches (Nat.lt_of_succ_lt w.next) lw no ob (.inr oa)
  have rz := (walk fb av).reaches (Nat.lt_of_succ_lt v.next) lv no oc (.inr ob)
  rw [u.left] at rx
  rw [w.left] at ry
  rw [v.left] at rz
  exact ⟨Pencil.live fr aw lw no hg oa ob oc,
    Pencil.live fb av lv no hg ob oc oa,
    Pencil.live fc au lu no hg oc oa ob,
    rx, ry, rz⟩

/-- A concurrent coordinated triple is immediately `Live` in all three cyclic
orientations and all three points lie in `reach S t O`. -/
theorem ConcurrentAt.live {t : ℕ} {g : Rechart}
    (hc : Coordinated S x y z) (h : ConcurrentAt S x y z O)
    (long : ∀ d, Long S d → t + 3 ≤ d) (hg : Pole S O g) :
    Live S t g x y z ∧ Live S t g y z x ∧ Live S t g z x y ∧
    x ∈ reach S t O ∧ y ∈ reach S t O ∧ z ∈ reach S t O :=
  h.live_at (coordinatedAt_of_coordinated hc long) hg

theorem concurrent_linear {M : Finset Homogeneous} {T : Triples} (h : linearTriple S T) :
    linearTriple S (ConcTriples S M T) := by
  rintro x y z ⟨ht, hc⟩
  obtain ⟨hr, hxy, hyz⟩ := h ht
  exact ⟨hr, ⟨hxy, hc.swap_xy⟩, ⟨hyz, hc.swap_yz⟩⟩

/-- Restricting a triple system to its concurrent triples increases `uncovered`
by at most `Grid.mass S S (NonConcPair S M T)` (with constant 1). -/
theorem concurrent_uncovered {M : Finset Homogeneous} (S : Finset Point) (T : Triples) :
    uncovered S (ConcTriples S M T) ≤ uncovered S T + Grid.mass S S (NonConcPair S M T) := by
  rw [← miss_mass, ← miss_mass]
  apply le_trans _ (mass_or S (misses S T) (NonConcPair S M T))
  apply mono
  rintro x _ y _ ⟨hne, hno⟩
  by_cases hT : ∃ z ∈ S, T x y z
  · obtain ⟨z, hz, ht⟩ := hT
    exact .inr ⟨z, ht, fun hc => hno ⟨z, hz, ht, hc⟩⟩
  · exact .inl ⟨hne, hT⟩

theorem NonConcurrentAt.distinct_and_noncollinear (h : NonConcurrentAt S x y z O P Q) :
    O ≠ P ∧ P ≠ Q ∧ Q ≠ O ∧ det O P Q ≠ 0 := by
  obtain ⟨A, B, C, fr, no, np, nq, oa, ob, pb, pc, qc, qa, hne⟩ := h
  exact nonconcurrent_triangle fr.1.line fr.2.1.line fr.2.2.1.line
    fr.2.2.2.1 fr.2.2.2.2.1 fr.2.2.2.2.2 no np nq oa ob pb pc qc qa hne

theorem NonConcurrentAt.unique_at {m : ℕ} {O' P' Q' : Homogeneous}
    (hc : CoordinatedAt S m x y z)
    (h1 : NonConcurrentAt S x y z O P Q) (h2 : NonConcurrentAt S x y z O' P' Q') :
    O = O' ∧ P = P' ∧ Q = Q' := by
  obtain ⟨_, _, _, _, _, _, A, B, C, _, _, _, _, uniq⟩ := hc
  obtain ⟨A₁, B₁, C₁, fr₁, no, np, nq, oa, ob, pb, pc, qc, qa, _⟩ := h1
  obtain ⟨A₂, B₂, C₂, fr₂, no', np', nq', oa', ob', pb', pc', qc', qa', _⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ := uniq A₁ B₁ C₁ fr₁
  obtain ⟨rfl, rfl, rfl⟩ := uniq A₂ B₂ C₂ fr₂
  exact ⟨single fr₁.1.line fr₁.2.1.line fr₁.2.2.2.1 no no' oa ob oa' ob',
    single fr₁.2.1.line fr₁.2.2.1.line fr₁.2.2.2.2.1 np np' pb pc pb' pc',
    single fr₁.2.2.1.line fr₁.1.line fr₁.2.2.2.2.2 nq nq' qc qa qc' qa'⟩

theorem NonConcurrentAt.unique {O' P' Q' : Homogeneous} (hc : Coordinated S x y z)
    (h1 : NonConcurrentAt S x y z O P Q) (h2 : NonConcurrentAt S x y z O' P' Q') :
    O = O' ∧ P = P' ∧ Q = Q' :=
  h1.unique_at (coordinatedAt_of_coordinated hc fun _ _ => Nat.zero_le _) h2

theorem NonConcurrentAt.not_concurrent_at {M : Finset Homogeneous} {m : ℕ}
    (hc : CoordinatedAt S m x y z) (h : NonConcurrentAt S x y z O P Q) :
    ¬ Concurrent S M x y z := by
  rintro ⟨R, _, A', B', C', fr', nr, ra, rb, rc⟩
  obtain ⟨_, _, _, _, _, _, A, B, C, _, _, _, _, uniq⟩ := hc
  obtain ⟨A₁, B₁, C₁, fr₁, no, np, _, oa, ob, pb, pc, _, _, hne⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := uniq A₁ B₁ C₁ fr₁
  obtain ⟨rfl, rfl, rfl⟩ := uniq A' B' C' fr'
  have e1 : O = R := single fr₁.1.line fr₁.2.1.line fr₁.2.2.2.1 no nr oa ob ra rb
  have e2 : P = R := single fr₁.2.1.line fr₁.2.2.1.line fr₁.2.2.2.2.1 np nr pb pc rb rc
  exact hne (e1.trans e2.symm)

theorem NonConcurrentAt.not_concurrent {M : Finset Homogeneous} (hc : Coordinated S x y z)
    (h : NonConcurrentAt S x y z O P Q) : ¬ Concurrent S M x y z :=
  h.not_concurrent_at (coordinatedAt_of_coordinated hc fun _ _ => Nat.zero_le _)

theorem NonConcurrentAt.pairPool_mem_and_card_at {t : ℕ}
    (hc : CoordinatedAt S (t + 3) x y z) (ht : 3 ≤ t)
    (h : NonConcurrentAt S x y z O P Q) :
    x ∈ pairPool S Q O ∧ y ∈ pairPool S O P ∧ z ∈ pairPool S P Q ∧
    t ≤ (pairPool S Q O).card ∧ t ≤ (pairPool S O P).card ∧ t ≤ (pairPool S P Q).card := by
  obtain ⟨w, v, u, hlw, hlv, hlu, A, B, C, fr, aw, av, au, uniq⟩ := hc
  obtain ⟨A', B', C', fr', no, np, nq, oa, ob, pb, pc, qc, qa, hne⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := uniq A' B' C' fr'
  obtain ⟨hOP, hPQ, hQO, _⟩ := nonconcurrent_triangle fr.1.line fr.2.1.line fr.2.2.1.line
    fr.2.2.2.1 fr.2.2.2.2.1 fr.2.2.2.2.2 no np nq oa ob pb pc qc qa hne
  have fb := frame_rot fr
  have fc := frame_rot fb
  have hy : y ∈ pairPool S O P := by
    rw [← w.left]
    exact (walk fr aw).mem_pairPool aw.2.1 (by omega) (Nat.lt_of_succ_lt w.next)
      no np hOP ob (.inr oa) pb (.inl pc)
  have hz : z ∈ pairPool S P Q := by
    rw [← v.left]
    exact (walk fb av).mem_pairPool av.2.1 (by omega) (Nat.lt_of_succ_lt v.next)
      np nq hPQ pc (.inr pb) qc (.inl qa)
  have hx : x ∈ pairPool S Q O := by
    rw [← u.left]
    exact (walk fc au).mem_pairPool au.2.1 (by omega) (Nat.lt_of_succ_lt u.next)
      nq no hQO qa (.inr qc) oa (.inl ob)
  have cy : t ≤ (pairPool S O P).card :=
    (show t ≤ w.d.m by omega).trans
      ((walk fr aw).le_card_pairPool aw.2.1 (by omega) no np hOP ob (.inr oa) pb (.inl pc))
  have cz : t ≤ (pairPool S P Q).card :=
    (show t ≤ v.d.m by omega).trans
      ((walk fb av).le_card_pairPool av.2.1 (by omega) np nq hPQ pc (.inr pb) qc (.inl qa))
  have cx : t ≤ (pairPool S Q O).card :=
    (show t ≤ u.d.m by omega).trans
      ((walk fc au).le_card_pairPool au.2.1 (by omega) nq no hQO qa (.inr qc) oa (.inl ob))
  exact ⟨hx, hy, hz, cx, cy, cz⟩

theorem NonConcurrentAt.pairPool_mem_and_card {t : ℕ}
    (hc : Coordinated S x y z) (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (h : NonConcurrentAt S x y z O P Q) :
    x ∈ pairPool S Q O ∧ y ∈ pairPool S O P ∧ z ∈ pairPool S P Q ∧
    t ≤ (pairPool S Q O).card ∧ t ≤ (pairPool S O P).card ∧ t ≤ (pairPool S P Q).card :=
  h.pairPool_mem_and_card_at (coordinatedAt_of_coordinated hc long) ht

/-- **Main Non-Concurrent Triple Decomposition (parameterized length)**: Every
`CoordinatedAt S (t + 3) x y z` triple is either concurrent at a center `O ∈ M`,
or maps to a unique pairwise distinct, non-collinear projective triangle
`(O, P, Q) ∈ M³` with `x ∈ pairPool S Q O`, `y ∈ pairPool S O P`,
`z ∈ pairPool S P Q` and all three pool sizes `≥ t`. -/
theorem coordinated_dichotomy_at {M : Finset Homogeneous} {t : ℕ}
    (m : joints S M) (ht : 3 ≤ t) (hc : CoordinatedAt S (t + 3) x y z) :
    Concurrent S M x y z ∨
    ∃ O ∈ M, ∃ P ∈ M, ∃ Q ∈ M,
      NonConcurrentAt S x y z O P Q ∧
      (∀ O' P' Q', NonConcurrentAt S x y z O' P' Q' → O' = O ∧ P' = P ∧ Q' = Q) ∧
      O ≠ P ∧ P ≠ Q ∧ Q ≠ O ∧ det O P Q ≠ 0 ∧
      x ∈ pairPool S Q O ∧ y ∈ pairPool S O P ∧ z ∈ pairPool S P Q ∧
      t ≤ (pairPool S Q O).card ∧ t ≤ (pairPool S O P).card ∧ t ≤ (pairPool S P Q).card := by
  obtain ⟨w, v, u, lw, lv, lu, A, B, C, fr, aw, av, au, uniq⟩ := hc
  have hc' : CoordinatedAt S (t + 3) x y z :=
    ⟨w, v, u, lw, lv, lu, A, B, C, fr, aw, av, au, uniq⟩
  obtain ⟨O, hO, oa, ob⟩ := m.2 A (axis_in fr.1) B (axis_in fr.2.1) fr.2.2.2.1
  obtain ⟨P, hP, pb, pc⟩ := m.2 B (axis_in fr.2.1) C (axis_in fr.2.2.1) fr.2.2.2.2.1
  obtain ⟨Q, hQ, qc, qa⟩ := m.2 C (axis_in fr.2.2.1) A (axis_in fr.1) fr.2.2.2.2.2
  have no := m.1 O hO
  have np := m.1 P hP
  have nq := m.1 Q hQ
  by_cases hOP : O = P
  · left
    exact ⟨O, hO, A, B, C, fr, no, oa, ob, hOP ▸ pc⟩
  · right
    have hnc : NonConcurrentAt S x y z O P Q :=
      ⟨A, B, C, fr, no, np, nq, oa, ob, pb, pc, qc, qa, hOP⟩
    obtain ⟨h1, h2, h3, hdet⟩ := hnc.distinct_and_noncollinear
    obtain ⟨hx, hy, hz, cx, cy, cz⟩ := hnc.pairPool_mem_and_card_at hc' ht
    refine ⟨O, hO, P, hP, Q, hQ, hnc,
      fun O' P' Q' h' => h'.unique_at hc' hnc, h1, h2, h3, hdet, hx, hy, hz, cx, cy, cz⟩

theorem coordinated_dichotomy {M : Finset Homogeneous} {t : ℕ}
    (m : joints S M) (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (hc : Coordinated S x y z) :
    Concurrent S M x y z ∨
    ∃ O ∈ M, ∃ P ∈ M, ∃ Q ∈ M,
      NonConcurrentAt S x y z O P Q ∧
      (∀ O' P' Q', NonConcurrentAt S x y z O' P' Q' → O' = O ∧ P' = P ∧ Q' = Q) ∧
      O ≠ P ∧ P ≠ Q ∧ Q ≠ O ∧ det O P Q ≠ 0 ∧
      x ∈ pairPool S Q O ∧ y ∈ pairPool S O P ∧ z ∈ pairPool S P Q ∧
      t ≤ (pairPool S Q O).card ∧ t ≤ (pairPool S O P).card ∧ t ≤ (pairPool S P Q).card :=
  coordinated_dichotomy_at m ht (coordinatedAt_of_coordinated hc long)

/-- General ordered-pair bound for `Regular` triples constrained to `U × V × W`:
any two coordinates determine the third by `Regular.unique`. -/
theorem regular_triple_pair_card_le (S U V W : Finset Point) (R : Point → Point → Point → Prop)
    (hR : ∀ x y z, R x y z → Regular S x y z ∧ x ∈ U ∧ y ∈ V ∧ z ∈ W) :
    Grid.mass S S (fun x y => ∃ z, R x y z) ≤
      min (U.card * V.card) (min (V.card * W.card) (W.card * U.card)) := by
  let E := (S ×ˢ S).filter fun p => ∃ z, R p.1 p.2 z
  have hE : Grid.mass S S (fun x y => ∃ z, R x y z) = E.card := by
    simp only [E, Grid.mass, card_filter, sum_product]
  rw [hE]
  have hUV : E.card ≤ U.card * V.card := by
    rw [← card_product]
    apply card_le_card
    intro ⟨x, y⟩ hxy
    obtain ⟨_, z, hz⟩ := mem_filter.mp hxy
    exact mem_product.mpr ⟨(hR x y z hz).2.1, (hR x y z hz).2.2.1⟩
  let pick : Point × Point → Point := fun p =>
    if h : ∃ z, R p.1 p.2 z then h.choose else (0, 0)
  have hpick : ∀ p ∈ E, R p.1 p.2 (pick p) := by
    intro p hp
    have hex : ∃ z, R p.1 p.2 z := (mem_filter.mp hp).2
    simpa only [pick, dite_eq_left hex] using hex.choose_spec
  have hVW : E.card ≤ V.card * W.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p => (p.2, pick p))
    · intro p hp
      have hr := hR p.1 p.2 (pick p) (hpick p hp)
      exact mem_product.mpr ⟨hr.2.2.1, hr.2.2.2⟩
    · intro p hp q hq heq
      have e2 : p.2 = q.2 := congrArg Prod.fst heq
      have ez : pick p = pick q := congrArg Prod.snd heq
      have rp := (hR p.1 p.2 (pick p) (hpick p hp)).1.swap.swap_last
      have rq := (hR q.1 q.2 (pick q) (hpick q hq)).1.swap.swap_last
      rw [← e2, ← ez] at rq
      exact Prod.ext (rp.unique rq) e2
  have hWU : E.card ≤ W.card * U.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p => (pick p, p.1))
    · intro p hp
      have hr := hR p.1 p.2 (pick p) (hpick p hp)
      exact mem_product.mpr ⟨hr.2.2.2, hr.2.1⟩
    · intro p hp q hq heq
      have ez : pick p = pick q := congrArg Prod.fst heq
      have e1 : p.1 = q.1 := congrArg Prod.snd heq
      have rp := (hR p.1 p.2 (pick p) (hpick p hp)).1.swap_last
      have rq := (hR q.1 q.2 (pick q) (hpick q hq)).1.swap_last
      rw [← e1, ← ez] at rq
      exact Prod.ext e1 (rp.unique rq)
  exact le_min hUV (le_min hVW hWU)

/-- For fixed `(O, P, Q)`, the number of ordered pairs `(x, y)` in `S × S`
belonging to a `T`-triple mapped to `(O, P, Q)` is at most the minimum of all
three pairwise products of `pairWeight S t` (parameterized by `CoordinatedAt`). -/
theorem nonConcPairAt_mass_le_weight_at {t : ℕ} {T : Triples}
    (ht : 3 ≤ t) (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z)
    (O P Q : Homogeneous) :
    Grid.mass S S (NonConcPairAt S T O P Q) ≤
      min (pairWeight S t O P * pairWeight S t P Q)
        (min (pairWeight S t P Q * pairWeight S t Q O)
             (pairWeight S t Q O * pairWeight S t O P)) := by
  by_cases hex : ∃ x y z, T x y z ∧ NonConcurrentAt S x y z O P Q
  · obtain ⟨x₀, y₀, z₀, hT₀, hnc₀⟩ := hex
    obtain ⟨_, _, _, cx₀, cy₀, cz₀⟩ := hnc₀.pairPool_mem_and_card_at (co _ _ _ hT₀) ht
    have wOP : pairWeight S t O P = (pairPool S O P).card := ite_eq_left cy₀
    have wPQ : pairWeight S t P Q = (pairPool S P Q).card := ite_eq_left cz₀
    have wQO : pairWeight S t Q O = (pairPool S Q O).card := ite_eq_left cx₀
    rw [wOP, wPQ, wQO]
    have hbound := regular_triple_pair_card_le S (pairPool S Q O) (pairPool S O P)
      (pairPool S P Q) (fun x y z => T x y z ∧ NonConcurrentAt S x y z O P Q) (by
        rintro x y z ⟨hT, hnc⟩
        have hc := co x y z hT
        obtain ⟨w, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := id hc
        obtain ⟨hx, hy, hz, _⟩ := hnc.pairPool_mem_and_card_at hc ht
        exact ⟨w.central, hx, hy, hz⟩)
    refine hbound.trans ?_
    have h1 : (pairPool S O P).card * (pairPool S P Q).card ≥
        min ((pairPool S Q O).card * (pairPool S O P).card)
          (min ((pairPool S O P).card * (pairPool S P Q).card)
               ((pairPool S P Q).card * (pairPool S Q O).card)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : (pairPool S P Q).card * (pairPool S Q O).card ≥
        min ((pairPool S Q O).card * (pairPool S O P).card)
          (min ((pairPool S O P).card * (pairPool S P Q).card)
               ((pairPool S P Q).card * (pairPool S Q O).card)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h3 : (pairPool S Q O).card * (pairPool S O P).card ≥
        min ((pairPool S Q O).card * (pairPool S O P).card)
          (min ((pairPool S O P).card * (pairPool S P Q).card)
               ((pairPool S P Q).card * (pairPool S Q O).card)) :=
      min_le_left _ _
    exact le_min h1 (le_min h2 h3)
  · have hzero : Grid.mass S S (NonConcPairAt S T O P Q) = 0 := by
      rw [Grid.mass]
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      rintro ⟨z, hT, hnc⟩
      exact hex ⟨x, y, z, hT, hnc⟩
    rw [hzero]
    exact Nat.zero_le _

theorem nonConcPairAt_mass_le_weight {t : ℕ} {T : Triples}
    (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (co : ∀ x y z, T x y z → Coordinated S x y z) (O P Q : Homogeneous) :
    Grid.mass S S (NonConcPairAt S T O P Q) ≤
      min (pairWeight S t O P * pairWeight S t P Q)
        (min (pairWeight S t P Q * pairWeight S t Q O)
             (pairWeight S t Q O * pairWeight S t O P)) :=
  nonConcPairAt_mass_le_weight_at ht (fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long) O P Q

theorem nonConcPairAt_mass_le_pool_at {t : ℕ} {T : Triples}
    (ht : 3 ≤ t) (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z)
    (O P Q : Homogeneous) :
    Grid.mass S S (NonConcPairAt S T O P Q) ≤
      min ((pairPool S O P).card * (pairPool S P Q).card)
        (min ((pairPool S P Q).card * (pairPool S Q O).card)
             ((pairPool S Q O).card * (pairPool S O P).card)) := by
  refine (nonConcPairAt_mass_le_weight_at ht co O P Q).trans ?_
  have h1 := Nat.mul_le_mul (pairWeight_le_card S t O P) (pairWeight_le_card S t P Q)
  have h2 := Nat.mul_le_mul (pairWeight_le_card S t P Q) (pairWeight_le_card S t Q O)
  have h3 := Nat.mul_le_mul (pairWeight_le_card S t Q O) (pairWeight_le_card S t O P)
  exact le_min ((min_le_left _ _).trans h1)
    (le_min ((min_le_right _ _).trans ((min_le_left _ _).trans h2))
            ((min_le_right _ _).trans ((min_le_right _ _).trans h3)))

theorem nonConcPairAt_mass_le_pool {t : ℕ} {T : Triples}
    (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (co : ∀ x y z, T x y z → Coordinated S x y z) (O P Q : Homogeneous) :
    Grid.mass S S (NonConcPairAt S T O P Q) ≤
      min ((pairPool S O P).card * (pairPool S P Q).card)
        (min ((pairPool S P Q).card * (pairPool S Q O).card)
             ((pairPool S Q O).card * (pairPool S O P).card)) :=
  nonConcPairAt_mass_le_pool_at ht (fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long) O P Q

/-- **Global Non-Concurrent Pair Bound (parameterized length)**: The total number
of ordered pairs in `S × S` belonging to non-concurrent triples of `T` is bounded
by the weighted triangle sum over `M³` using `pairWeight S t`. -/
theorem nonConcPair_mass_le_at {M : Finset Homogeneous} {t : ℕ} {T : Triples}
    (m : joints S M) (ht : 3 ≤ t)
    (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z) :
    Grid.mass S S (NonConcPair S M T) ≤
      ∑ O ∈ M, ∑ P ∈ M, ∑ Q ∈ M,
        min (pairWeight S t O P * pairWeight S t P Q)
          (min (pairWeight S t P Q * pairWeight S t Q O)
               (pairWeight S t Q O * pairWeight S t O P)) := by
  let E := (S ×ˢ S).filter fun p => NonConcPair S M T p.1 p.2
  let slice : Homogeneous × Homogeneous × Homogeneous → Finset (Point × Point) :=
    fun t' => (S ×ˢ S).filter fun p => NonConcPairAt S T t'.1 t'.2.1 t'.2.2 p.1 p.2
  have hE : Grid.mass S S (NonConcPair S M T) = E.card := by
    simp only [E, Grid.mass, card_filter, sum_product]
  have hsub : E ⊆ (M ×ˢ (M ×ˢ M)).biUnion slice := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hmem, z, hT, hnc⟩ := mem_filter.mp hxy
    rcases coordinated_dichotomy_at m ht (co x y z hT) with hc | ⟨O, hO, P, hP, Q, hQ, htri, _⟩
    · exact (hnc hc).elim
    · exact mem_biUnion.mpr ⟨(O, P, Q),
        mem_product.mpr ⟨hO, mem_product.mpr ⟨hP, hQ⟩⟩,
        mem_filter.mpr ⟨hmem, z, hT, htri⟩⟩
  rw [hE]
  calc
    E.card ≤ ((M ×ˢ (M ×ˢ M)).biUnion slice).card := card_le_card hsub
    _ ≤ ∑ t' ∈ M ×ˢ (M ×ˢ M), (slice t').card := card_biUnion_le
    _ = ∑ O ∈ M, ∑ P ∈ M, ∑ Q ∈ M, Grid.mass S S (NonConcPairAt S T O P Q) := by
          rw [sum_product]
          refine sum_congr rfl fun O _ => ?_
          rw [sum_product]
          refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
          simp only [slice, Grid.mass, card_filter, sum_product]
    _ ≤ _ := sum_le_sum fun O _ => sum_le_sum fun P _ => sum_le_sum fun Q _ =>
          nonConcPairAt_mass_le_weight_at ht co O P Q

theorem nonConcPair_mass_le {M : Finset Homogeneous} {t : ℕ} {T : Triples}
    (m : joints S M) (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (co : ∀ x y z, T x y z → Coordinated S x y z) :
    Grid.mass S S (NonConcPair S M T) ≤
      ∑ O ∈ M, ∑ P ∈ M, ∑ Q ∈ M,
        min (pairWeight S t O P * pairWeight S t P Q)
          (min (pairWeight S t P Q * pairWeight S t Q O)
               (pairWeight S t Q O * pairWeight S t O P)) :=
  nonConcPair_mass_le_at m ht (fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long)

/-- Exact identity between `Grid.mass` and the filtered `S ×ˢ S` cardinality of
`NonConcPair S M T`. -/
theorem nonConcPair_card_eq_mass {M : Finset Homogeneous} (S : Finset Point) (T : Triples) :
    ((S ×ˢ S).filter fun p => NonConcPair S M T p.1 p.2).card =
      Grid.mass S S (NonConcPair S M T) := by
  simp only [Grid.mass, card_filter, sum_product]

/-- Packaging of `(lbl, third)` directly matching `Orchard.Grid.pair_map_triangle_bound_of_sq_sum`
(parameterized by `CoordinatedAt S (t + 3)`). -/
theorem nonConcPair_exists_label_at {M : Finset Homogeneous} {t : ℕ} {T : Triples}
    (m : joints S M) (ht : 3 ≤ t)
    (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z) :
    ∃ (lbl : Point × Point → Homogeneous × Homogeneous × Homogeneous)
      (third : Point × Point → Point),
      (∀ e ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        let (i, j, k) := lbl e
        i ∈ M ∧ j ∈ M ∧ k ∈ M ∧
        e.1 ∈ pairPool S k i ∧ e.2 ∈ pairPool S i j ∧ third e ∈ pairPool S j k ∧
        t ≤ (pairPool S i j).card ∧ t ≤ (pairPool S j k).card ∧ t ≤ (pairPool S k i).card) ∧
      (∀ e₁ ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        ∀ e₂ ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        lbl e₁ = lbl e₂ → e₁.2 = e₂.2 → third e₁ = third e₂ → e₁.1 = e₂.1) := by
  let Bad := (S ×ˢ S).filter fun p => NonConcPair S M T p.1 p.2
  have hex : ∀ e : Point × Point, e ∈ Bad →
      ∃ z : Point, ∃ O P Q : Homogeneous,
        Regular S e.1 e.2 z ∧ O ∈ M ∧ P ∈ M ∧ Q ∈ M ∧
        e.1 ∈ pairPool S Q O ∧ e.2 ∈ pairPool S O P ∧ z ∈ pairPool S P Q ∧
        t ≤ (pairPool S O P).card ∧ t ≤ (pairPool S P Q).card ∧ t ≤ (pairPool S Q O).card := by
    intro ⟨x, y⟩ he
    obtain ⟨_, z, hT, hnc⟩ := mem_filter.mp he
    have hc := co x y z hT
    obtain ⟨w, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := id hc
    rcases coordinated_dichotomy_at m ht hc with hconc |
      ⟨O, hO, P, hP, Q, hQ, _, _, _, _, _, _, hx, hy, hz, cx, cy, cz⟩
    · exact (hnc hconc).elim
    · exact ⟨z, O, P, Q, w.central, hO, hP, hQ, hx, hy, hz, cy, cz, cx⟩
  let third : Point × Point → Point := fun e =>
    if h : e ∈ Bad then (hex e h).choose else (0, 0)
  let lbl : Point × Point → Homogeneous × Homogeneous × Homogeneous := fun e =>
    if h : e ∈ Bad then
      let h1 := (hex e h).choose_spec
      let h2 := h1.choose_spec
      let h3 := h2.choose_spec
      (h1.choose, h2.choose, h3.choose)
    else (⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩)
  have hspec : ∀ e (he : e ∈ Bad),
      let (i, j, k) := lbl e
      Regular S e.1 e.2 (third e) ∧ i ∈ M ∧ j ∈ M ∧ k ∈ M ∧
      e.1 ∈ pairPool S k i ∧ e.2 ∈ pairPool S i j ∧ third e ∈ pairPool S j k ∧
      t ≤ (pairPool S i j).card ∧ t ≤ (pairPool S j k).card ∧ t ≤ (pairPool S k i).card := by
    intro e he
    have ht' : third e = (hex e he).choose := dite_eq_left he
    have hl' : lbl e =
        ((hex e he).choose_spec.choose,
         (hex e he).choose_spec.choose_spec.choose,
         (hex e he).choose_spec.choose_spec.choose_spec.choose) := dite_eq_left he
    rw [ht', hl']
    exact (hex e he).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨lbl, third, ?_, ?_⟩
  · intro e he
    exact (hspec e he).2
  · intro e₁ h₁ e₂ h₂ _ hy hz
    have r₁ := (hspec e₁ h₁).1.swap.swap_last
    have r₂ := (hspec e₂ h₂).1.swap.swap_last
    rw [← hy, ← hz] at r₂
    exact r₁.unique r₂

theorem nonConcPair_exists_label {M : Finset Homogeneous} {t : ℕ} {T : Triples}
    (m : joints S M) (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d)
    (co : ∀ x y z, T x y z → Coordinated S x y z) :
    ∃ (lbl : Point × Point → Homogeneous × Homogeneous × Homogeneous)
      (third : Point × Point → Point),
      (∀ e ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        let (i, j, k) := lbl e
        i ∈ M ∧ j ∈ M ∧ k ∈ M ∧
        e.1 ∈ pairPool S k i ∧ e.2 ∈ pairPool S i j ∧ third e ∈ pairPool S j k ∧
        t ≤ (pairPool S i j).card ∧ t ≤ (pairPool S j k).card ∧ t ≤ (pairPool S k i).card) ∧
      (∀ e₁ ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        ∀ e₂ ∈ (S ×ˢ S).filter (fun p => NonConcPair S M T p.1 p.2),
        lbl e₁ = lbl e₂ → e₁.2 = e₂.2 → third e₁ = third e₂ → e₁.1 = e₂.1) :=
  nonConcPair_exists_label_at m ht (fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long)

/-! ## Section 5: Global `OP`-Line Active-Overlap Bound (Audited §4.2 at 8/5) -/

private theorem pole_ne_lift_of_good {g : Rechart} (hg : Pole S O g) (gp : g.good p) :
    O ≠ lift p := by
  intro e
  obtain ⟨s, ns, hs⟩ := hg.scale
  have h1 : dot g.c g.infinity = 0 := by
    rw [inf_eq, dt, jd, det_repeat_outer]
  rw [hs, dt, ds, dt, e, de] at h1
  exact mul_ne_zero ns gp h1

/-- Every point `y ∈ active S t g` (for `t ≥ 3` and a valid pole chart `g` at `O`)
lies on a rich axis `B ∈ axes S` through `O` that is `marked S t B O`, and `y`
is itself paid for `O` on `B`. -/
theorem Live.paid_axis {t : ℕ} {g : Rechart} (ho : Normal O) (hg : Pole S O g)
    (ht : 3 ≤ t) (hl : Live S t g p y r) :
    ∃ B ∈ axes S, y ∈ pointsOn S B ∧ On O B ∧ paid S B y O ∧ marked S t B O := by
  obtain ⟨d, i, b, c, hu, huf, hi0, hi1, rfl, _, htm⟩ := hl
  have hm5 := hu.valid.five
  have hq01 : d.q 0 ≠ d.q 1 := hu.valid.q_ne (by omega) (by omega) (by decide)
  have hr01 : d.r 0 ≠ d.r 1 := hu.valid.r_ne (by omega) (by omega) (by decide)
  have hpu : p ≠ d.u := run_p_ne_u hu.valid
  let A := line p d.u
  let B := line (d.q 0) (d.q 1)
  let C := line (d.r 0) (d.r 1)
  have hA : IsLine A := ⟨p, d.u, hpu, rfl⟩
  have hB : IsLine B := ⟨d.q 0, d.q 1, hq01, rfl⟩
  have hC : IsLine C := ⟨d.r 0, d.r 1, hr01, rfl⟩
  have hpA : p ∈ A := left_mem_line p d.u
  have huA : d.u ∈ A := right_mem_line p d.u
  have hOA : On O A := by
    rw [on_iff hA hpA huA hpu, det_cycle, det_cycle]
    exact (hg.col hu.pivot hu.off.1).mp hu.off.2.symm
  have hvA : d.v ∈ A := by
    have hne : O ≠ lift p := pole_ne_lift_of_good hg hu.pivot
    exact (through hA ho hOA hpA hne).mp ((hg.col hu.pivot huf.off.1).mp huf.off.2.symm)
  have hOB : On O B := by
    rw [on_iff hB (left_mem_line _ _) (right_mem_line _ _) hq01, det_cycle, det_cycle]
    exact (hg.col (hu.first 0 (by omega)).1 (hu.first 1 (by omega)).1).mp
      ((hu.first 0 (by omega)).2.trans (hu.first 1 (by omega)).2.symm)
  have hOC : On O C := by
    rw [on_iff hC (left_mem_line _ _) (right_mem_line _ _) hr01, det_cycle, det_cycle]
    exact (hg.col (hu.second 0 (by omega)).1 (hu.second 1 (by omega)).1).mp
      ((hu.second 0 (by omega)).2.trans (hu.second 1 (by omega)).2.symm)
  have hqB : ∀ j, j < d.m → d.q j ∈ B := fun j hj => by
    have hne : O ≠ lift (d.q 0) := pole_ne_lift_of_good hg (hu.first 0 (by omega)).1
    exact (through hB ho hOB (left_mem_line _ _) hne).mp
      ((hg.col (hu.first 0 (by omega)).1 (hu.first j hj).1).mp
        ((hu.first 0 (by omega)).2.trans (hu.first j hj).2.symm))
  have hrC : ∀ j, j < d.m → d.r j ∈ C := fun j hj => by
    have hne : O ≠ lift (d.r 0) := pole_ne_lift_of_good hg (hu.second 0 (by omega)).1
    exact (through hC ho hOC (left_mem_line _ _) hne).mp
      ((hg.col (hu.second 0 (by omega)).1 (hu.second j hj).1).mp
        ((hu.second 0 (by omega)).2.trans (hu.second j hj).2.symm))
  have hqA : ∀ j, j < d.m → d.q j ∉ A := fun j hj hmem => by
    have hne : O ≠ lift p := pole_ne_lift_of_good hg hu.pivot
    have eq := hg.same ho hA hOA hpA hmem hne hu.pivot (hu.first j hj).1
    exact hu.ab ((hu.first j hj).2.symm.trans eq.symm)
  have hqC : ∀ j, j < d.m → d.q j ∉ C := fun j hj hmem => by
    have hne : O ≠ lift (d.r 0) := pole_ne_lift_of_good hg (hu.second 0 (by omega)).1
    have eq := hg.same ho hC hOC (left_mem_line _ _) hmem hne
      (hu.second 0 (by omega)).1 (hu.first j hj).1
    exact hu.bc ((hu.first j hj).2.symm.trans (eq.symm.trans (hu.second 0 (by omega)).2))
  have hpB : p ∉ B := fun hmem => by
    have hne : O ≠ lift (d.q 0) := pole_ne_lift_of_good hg (hu.first 0 (by omega)).1
    have eq := hg.same ho hB hOB (left_mem_line _ _) hmem hne
      (hu.first 0 (by omega)).1 hu.pivot
    exact hu.ab ((hu.first 0 (by omega)).2.symm.trans eq)
  have hAB : A ≠ B := fun e => hqA 0 (by omega) (e ▸ hqB 0 (by omega))
  have hBC : B ≠ C := fun e => hqC 0 (by omega) (e ▸ hqB 0 (by omega))
  have hB_card : 5 ≤ (pointsOn S B).card := by
    apply hm5.trans
    rw [← card_range d.m]
    apply card_le_card_of_injOn d.q
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_pointsOn.mpr ⟨(hu.valid.central j hj').q_mem, hqB j hj'⟩
    · intro j hj k hk eq
      exact by_contra fun ne => hu.valid.q_ne (mem_range.mp hj) (mem_range.mp hk) ne eq
  have hB_ax : B ∈ axes S :=
    mem_filter.mpr ⟨mem_lines.mpr ⟨hB, (show 2 ≤ 5 by decide).trans hB_card⟩, hB_card⟩
  have hcols : ∀ j, j < d.m → d.q j ∈ B ∧ d.r j ∈ C := fun j hj => ⟨hqB j hj, hrC j hj⟩
  have hpaid_all : ∀ j, j < d.m → paid S B (d.q j) O := fun j hj => by
    by_cases h3 : 3 ≤ j
    · exact ⟨d.q (j - 1), ticket_rev_core hA hB hC hAB hBC hpA hvA hpB hu.valid hu.traced
        hcols hqA hqC h3 hj ho hOB (.inr hOA)⟩
    · exact ⟨d.q (j + 1), ticket_fwd_core hA hB hC hAB hBC hpA huA hpB hu.valid hu.traced
        hcols hqA hqC (by omega) ho hOB (.inr hOA)⟩
  have hmarked : marked S t B O := by
    unfold marked
    rw [← card_range t]
    apply card_le_card_of_injOn d.q
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_pointsOn.mpr ⟨(hu.valid.central j (by omega)).q_mem,
        hqB j (by omega)⟩, hpaid_all j (by omega)⟩
    · intro j hj k hk eq
      exact by_contra fun ne =>
        hu.valid.q_ne (by have := mem_range.mp hj; omega) (by have := mem_range.mp hk; omega) ne eq
  exact ⟨B, hB_ax, mem_pointsOn.mpr ⟨(hu.valid.central i (by omega)).q_mem, hqB i (by omega)⟩,
    hOB, hpaid_all i (by omega), hmarked⟩

theorem active_subset_reach_three {t : ℕ} {g : Rechart} (ho : Normal O) (hg : Pole S O g)
    (ht : 3 ≤ t) : active S t g ⊆ reach S t O := by
  intro y hy
  obtain ⟨_, p, r, hl⟩ := mem_filter.mp hy
  obtain ⟨B, hB, hyB, _, _, hm⟩ := hl.paid_axis ho hg ht
  exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hm⟩, hyB⟩

/-- Global `OP`-line bound for active overlaps (audited §4.2): each `(x, B)` has
at most 4 paid centers (`PTickets.four`), hence at most `4 * 3 = 12` ordered
distinct pairs `(O, P) ∈ H × H`, yielding a squared sum bounded by
`180 * |H|^2 * defects S` (extending the `OP`-line barrier to `α < 8/5`). -/
theorem active_join_sum_sq_le {H : Finset Homogeneous} {G : Homogeneous → Rechart} {t : ℕ}
    (hH : ∀ O ∈ H, Normal O ∧ Pole S O (G O)) (ht : 3 ≤ t) :
    (∑ O ∈ H, ∑ P ∈ H,
      if O = P then 0
      else (active S t (G O) ∩ active S t (G P) ∩ joinSet S O P).card) ^ 2 ≤
      180 * H.card ^ 2 * defects S := by
  let J := (axes S).filter fun B => 2 ≤ (H.filter fun O => On O B).card
  have hpair_sub : ∀ O ∈ H, ∀ P ∈ H, O ≠ P →
      active S t (G O) ∩ active S t (G P) ∩ joinSet S O P ⊆
        J.biUnion fun B => (pointsOn S B).filter fun x =>
          On O B ∧ On P B ∧ paid S B x O ∧ paid S B x P := by
    intro O hO P hP hne x hx
    obtain ⟨h12, hjoin⟩ := mem_inter.mp hx
    obtain ⟨h1, h2⟩ := mem_inter.mp h12
    obtain ⟨_, p₁, r₁, hl₁⟩ := mem_filter.mp h1
    obtain ⟨_, p₂, r₂, hl₂⟩ := mem_filter.mp h2
    obtain ⟨B₁, hB₁, hxB₁, hOB₁, hpO, _⟩ := hl₁.paid_axis (hH O hO).1 (hH O hO).2 ht
    obtain ⟨B₂, hB₂, hxB₂, hPB₂, hpP, _⟩ := hl₂.paid_axis (hH P hP).1 (hH P hP).2 ht
    have hdet : det O P (lift x) = 0 := (mem_filter.mp hjoin).2
    have hOx : O ≠ lift x := by
      obtain ⟨d, i, _, _, hu, _, _, hi1, rfl, _, _⟩ := hl₁
      exact pole_ne_lift_of_good (hH O hO).2 (hu.first i (by omega)).1
    have hPx : P ≠ lift x := by
      obtain ⟨d, i, _, _, hu, _, _, hi1, rfl, _, _⟩ := hl₂
      exact pole_ne_lift_of_good (hH P hP).2 (hu.first i (by omega)).1
    have hPB₁ : On P B₁ := by
      have indOx : Independent O (lift x) :=
        ProjectiveCubic.independent_of_ne (hH O hO).1 (ProjectiveCubic.normal_lift x) hOx
      have hd' : det O (lift x) P = 0 := by
        rw [← det_cycle, det_flip P, neg_eq_zero]
        exact hdet
      exact vanishes indOx hOB₁ ((rm (ax hB₁)).mpr (mem_pointsOn.mp hxB₁).2) hd'
    have hOB₂ : On O B₂ := by
      have indPx : Independent P (lift x) :=
        ProjectiveCubic.independent_of_ne (hH P hP).1 (ProjectiveCubic.normal_lift x) hPx
      have hd' : det P (lift x) O = 0 := by
        rw [det_cycle, det_cycle]
        exact hdet
      exact vanishes indPx hPB₂ ((rm (ax hB₂)).mpr (mem_pointsOn.mp hxB₂).2) hd'
    have hBeq : B₁ = B₂ := axis_unique_of_ne (ax hB₁) (ax hB₂) (hH O hO).1 (hH P hP).1
      hne hOB₁ hOB₂ hPB₁ hPB₂
    subst hBeq
    have hB_in_J : B₁ ∈ J := by
      refine mem_filter.mpr ⟨hB₁, ?_⟩
      have hsub2 : ({O, P} : Finset Homogeneous) ⊆ H.filter fun R => On R B₁ := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact mem_filter.mpr ⟨hO, hOB₁⟩
        · exact mem_filter.mpr ⟨hP, hPB₁⟩
      exact (show 2 ≤ ({O, P} : Finset Homogeneous).card by rw [card_pair hne]).trans
        (card_le_card hsub2)
    exact mem_biUnion.mpr ⟨B₁, hB_in_J, mem_filter.mpr ⟨hxB₁, hOB₁, hPB₁, hpO, hpP⟩⟩
  have hsum_le :
      (∑ O ∈ H, ∑ P ∈ H,
        if O = P then 0
        else (active S t (G O) ∩ active S t (G P) ∩ joinSet S O P).card) ≤
      12 * ∑ B ∈ J, (pointsOn S B).card := by
    have h1 : ∀ O ∈ H, ∀ P ∈ H,
        (if O = P then 0
          else (active S t (G O) ∩ active S t (G P) ∩ joinSet S O P).card) ≤
        ∑ B ∈ J, ((pointsOn S B).filter fun x =>
          O ≠ P ∧ paid S B x O ∧ paid S B x P).card := by
      intro O hO P hP
      by_cases hne : O = P
      · simp [hne]
      · rw [ite_eq_right hne]
        refine (card_le_card (hpair_sub O hO P hP hne)).trans (card_biUnion_le.trans ?_)
        refine sum_le_sum fun B _ => card_le_card fun x hx => ?_
        obtain ⟨hxB, _, _, hpO, hpP⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxB, hne, hpO, hpP⟩
    calc
      _ ≤ ∑ O ∈ H, ∑ P ∈ H, ∑ B ∈ J, ((pointsOn S B).filter fun x =>
            O ≠ P ∧ paid S B x O ∧ paid S B x P).card :=
        sum_le_sum fun O hO => sum_le_sum fun P hP => h1 O hO P hP
      _ = ∑ B ∈ J, ∑ O ∈ H, ∑ P ∈ H, ((pointsOn S B).filter fun x =>
            O ≠ P ∧ paid S B x O ∧ paid S B x P).card := by
        have hcomm : ∀ O ∈ H, ∑ P ∈ H, ∑ B ∈ J, ((pointsOn S B).filter fun x =>
              O ≠ P ∧ paid S B x O ∧ paid S B x P).card =
            ∑ B ∈ J, ∑ P ∈ H, ((pointsOn S B).filter fun x =>
              O ≠ P ∧ paid S B x O ∧ paid S B x P).card := fun _ _ => sum_comm
        rw [sum_congr rfl hcomm, sum_comm]
      _ ≤ ∑ B ∈ J, 12 * (pointsOn S B).card := by
        refine sum_le_sum fun B hB => ?_
        have hBax : B ∈ axes S := (mem_filter.mp hB).1
        have hswap : ∑ O ∈ H, ∑ P ∈ H, ((pointsOn S B).filter fun x =>
              O ≠ P ∧ paid S B x O ∧ paid S B x P).card =
            ∑ x ∈ pointsOn S B,
              ((H.filter (paid S B x)).offDiag).card := by
          rw [← sum_product']
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← card_filter]
          congr 1
          ext ⟨O, P⟩
          simp only [mem_filter, mem_product, mem_offDiag]
          tauto
        rw [hswap, mul_comm]
        refine sum_le_card_nsmul _ _ 12 fun x _ => ?_
        have h4 : (H.filter (paid S B x)).card ≤ 4 := four H S (ax hBax) x
        rw [offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul h4 (show (H.filter (paid S B x)).card - 1 ≤ 3 by omega)
      _ = 12 * ∑ B ∈ J, (pointsOn S B).card := (mul_sum _ _ _).symm
  have hJ_card : 2 * J.card ≤ H.card ^ 2 := by
    let pairOf : Set Point → Finset (Homogeneous × Homogeneous) :=
      fun B => (H.filter fun O => On O B).offDiag
    have hdisj : Set.PairwiseDisjoint (J : Set (Set Point)) pairOf := by
      intro B₁ hB₁ B₂ hB₂ hne
      show Disjoint (pairOf B₁) (pairOf B₂)
      rw [Finset.disjoint_left]
      intro ⟨O, P⟩ h1 h2
      obtain ⟨hO1, hP1, hOP⟩ := mem_offDiag.mp h1
      obtain ⟨hO2, hP2, _⟩ := mem_offDiag.mp h2
      obtain ⟨hOH, hOB₁⟩ := mem_filter.mp hO1
      obtain ⟨hPH, hPB₁⟩ := mem_filter.mp hP1
      obtain ⟨_, hOB₂⟩ := mem_filter.mp hO2
      obtain ⟨_, hPB₂⟩ := mem_filter.mp hP2
      exact hne (axis_unique_of_ne (ax (mem_filter.mp hB₁).1) (ax (mem_filter.mp hB₂).1)
        (hH O hOH).1 (hH P hPH).1 hOP hOB₁ hOB₂ hPB₁ hPB₂)
    have hsubH : J.biUnion pairOf ⊆ H.offDiag := by
      intro ⟨O, P⟩ hp
      obtain ⟨B, _, hpB⟩ := mem_biUnion.mp hp
      obtain ⟨hO, hP, hOP⟩ := mem_offDiag.mp hpB
      exact mem_offDiag.mpr ⟨(mem_filter.mp hO).1, (mem_filter.mp hP).1, hOP⟩
    have hge2 : ∀ B ∈ J, 2 ≤ (pairOf B).card := by
      intro B hB
      have h2 : 2 ≤ (H.filter fun O => On O B).card := (mem_filter.mp hB).2
      dsimp only [pairOf]
      rw [offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul h2 (show 1 ≤ (H.filter fun O => On O B).card - 1 by omega)
    have hsum2 : 2 * J.card ≤ (J.biUnion pairOf).card := by
      rw [card_biUnion hdisj, mul_comm]
      exact card_nsmul_le_sum J _ 2 hge2
    have hoff : H.offDiag.card ≤ H.card ^ 2 := by
      rw [offDiag_card, sq]
      exact Nat.sub_le _ _
    exact hsum2.trans ((card_le_card hsubH).trans hoff)
  have hsq_sum : 2 * (∑ B ∈ J, (pointsOn S B).card ^ 2) ≤ 5 * defects S := by
    have h4 : 4 * (∑ B ∈ J, (pointsOn S B).card ^ 2) ≤ 10 * defects S := by
      calc
        4 * (∑ B ∈ J, (pointsOn S B).card ^ 2)
            = ∑ B ∈ J, 4 * (pointsOn S B).card ^ 2 := mul_sum _ _ _
        _ ≤ ∑ B ∈ J, 5 * ((pointsOn S B).card * ((pointsOn S B).card - 1)) := by
          refine sum_le_sum fun B hB => ?_
          have hs : 5 ≤ (pointsOn S B).card := (mem_filter.mp (mem_filter.mp hB).1).2
          have h45 : 4 * (pointsOn S B).card ≤ 5 * ((pointsOn S B).card - 1) := by omega
          calc
            4 * (pointsOn S B).card ^ 2 = (pointsOn S B).card * (4 * (pointsOn S B).card) := by ring
            _ ≤ (pointsOn S B).card * (5 * ((pointsOn S B).card - 1)) := Nat.mul_le_mul_left _ h45
            _ = 5 * ((pointsOn S B).card * ((pointsOn S B).card - 1)) := by ring
        _ ≤ ∑ B ∈ axes S, 5 * ((pointsOn S B).card * ((pointsOn S B).card - 1)) :=
          sum_le_sum_of_subset (filter_subset _ _)
        _ = 5 * ∑ B ∈ axes S, (pointsOn S B).card * ((pointsOn S B).card - 1) := (mul_sum _ _ _).symm
        _ ≤ 5 * (2 * defects S) := Nat.mul_le_mul_left 5 (axes_pairs_le_two_defects S)
        _ = 10 * defects S := by ring
    omega
  have hcs : (∑ B ∈ J, (pointsOn S B).card) ^ 2 ≤ J.card * (∑ B ∈ J, (pointsOn S B).card ^ 2) := by
    have h := sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℕ)) (fun B => (pointsOn S B).card)
    simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using h
  have h4cs : 4 * (∑ B ∈ J, (pointsOn S B).card) ^ 2 ≤ 5 * H.card ^ 2 * defects S := by
    calc
      4 * (∑ B ∈ J, (pointsOn S B).card) ^ 2
          ≤ 4 * (J.card * (∑ B ∈ J, (pointsOn S B).card ^ 2)) := Nat.mul_le_mul_left 4 hcs
      _ = (2 * J.card) * (2 * (∑ B ∈ J, (pointsOn S B).card ^ 2)) := by ring
      _ ≤ H.card ^ 2 * (5 * defects S) := Nat.mul_le_mul hJ_card hsq_sum
      _ = 5 * H.card ^ 2 * defects S := by ring
  calc
    (∑ O ∈ H, ∑ P ∈ H,
        if O = P then 0
        else (active S t (G O) ∩ active S t (G P) ∩ joinSet S O P).card) ^ 2
        ≤ (12 * ∑ B ∈ J, (pointsOn S B).card) ^ 2 := Nat.pow_le_pow_left hsum_le 2
    _ = 36 * (4 * (∑ B ∈ J, (pointsOn S B).card) ^ 2) := by ring
    _ ≤ 36 * (5 * H.card ^ 2 * defects S) := Nat.mul_le_mul_left 36 h4cs
    _ = 180 * H.card ^ 2 * defects S := by ring

#print axioms concurrency_iff
#print axioms nonconcurrent_triangle
#print axioms Walk.ticket_rev
#print axioms Walk.marks_both
#print axioms pairPool_sq_sum
#print axioms pairWeight_sum
#print axioms coordinated_dichotomy_at
#print axioms coordinated_dichotomy
#print axioms nonConcPairAt_mass_le_weight_at
#print axioms nonConcPairAt_mass_le_weight
#print axioms nonConcPair_mass_le_at
#print axioms nonConcPair_mass_le
#print axioms nonConcPair_exists_label_at
#print axioms nonConcPair_exists_label
#print axioms concurrent_uncovered
#print axioms active_subset_reach_three
#print axioms active_join_sum_sq_le

end Orchard.RealRows.TheoremC.Pencil
