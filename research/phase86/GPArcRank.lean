import research.translation.SweepMovement

/-! This is the proof of the repository's SweepMovement.exists_paramRanking
    strengthened to retain two facts hidden by its existential conclusion.
    The sampling abscissae are monotone and each label has ≤3 tracks.
    The movement argument and its constants are unchanged. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Orchard.Wiring (Before rank rank_lt Separates)
theorem arc_drift (k : ℕ → ℕ → ℝ) (c d i j : ℕ) (h : i ≤ j) :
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

theorem arc_strict_before {D : Finset ℕ} {key : ℕ → ℕ → ℝ} {a b : ℕ} (t : ℕ)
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
theorem ordered_paramRanking (S : Finset Point) (F : Finset (Finset Point))
    (hs : ∀ X ∈ F, Support S X) :
    ∃ w : ParamRanking F S.card (∑ X ∈ F, X.card) (3 * F.card) (594 * F.card ^ 2),
      Monotone (fun t => (w.point t).1) ∧
      ∀ X, (w.tracks.filter (fun c => w.label c = X)).card ≤ 3 := by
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
  have hthree (X) : (C.filter fun c => label c = X).card ≤ 3 := by
    refine le_trans (card_le_card_of_injOn (t := range 3) (fun c => c % 3)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_) (card_range 3).le
    intro c hc d hd he
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    have hcd : label c = label d := hc'.trans hd'.symm
    have hc3 : c / 3 < F.card := by have := mem_range.mp hc; omega
    have hd3 : d / 3 < F.card := by have := mem_range.mp hd; omega
    have hsub : F.equivFin.symm ⟨c / 3,hc3⟩ = F.equivFin.symm ⟨d / 3,hd3⟩ := by
      apply Subtype.ext
      simpa only [label,dite_eq_left hc3,dite_eq_left hd3] using hcd
    have hh := congrArg Fin.val (F.equivFin.symm.injective hsub)
    change c / 3 = d / 3 at hh
    change c % 3 = d % 3 at he
    omega
  refine ⟨⟨C, hCcard.le, label, valid, v, base, width, hvol,
    fun c t => (before C br.key c t).card,
    fun c t => ∑ d ∈ C, (changes br.key c d t).card,
    ?_, htotvar, ?_, ?_, ?_⟩,hmono,hthree⟩
  · intro t c hc d hd he
    rcases lt_trichotomy (br.key t c) (br.key t d) with hlt | heq | hgt
    · exact False.elim ((arc_strict_before t hc hlt).ne he)
    · exact hinjKey t hc hd heq
    · exact False.elim ((arc_strict_before t hd hgt).ne he.symm)
  · intro c _ i j hij
    exact sum_le_sum fun d _ => (arc_drift br.key c d i j hij).1
  · intro c _ i j hij
    unfold before
    simp only [card_filter, ← sum_add_distrib]
    exact ⟨sum_le_sum fun d _ => (arc_drift br.key c d i j hij).2.1,
      sum_le_sum fun d _ => (arc_drift br.key c d i j hij).2.2⟩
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


#print axioms arc_drift
#print axioms arc_strict_before
#print axioms ordered_paramRanking
end Orchard.RealRows.TheoremC
end
