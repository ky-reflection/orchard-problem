import research.translation.CRealGraphs
import research.translation.CBranches

/-! Construct the branch representation globally. Sorting by (x,y)
allows repeated abscissas. A critical abscissa can be charged only once
when entering and once when leaving, regardless of repetitions. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

theorem change_bound (u : ℕ → ℝ) (hu : Monotone u) (P : ℝ → Prop)
    (E : Finset ℝ) (hc : ∀ l r : ℝ, l ≤ r → (∀ t ∈ Set.Icc l r, t ∉ E) → (P l ↔ P r))
    (n : ℕ) :
    ((range n).filter fun i => ¬ (P (u i) ↔ P (u (i+1)))).card ≤ E.card * 2 := by
  let L := fun t => (range n).filter fun i => u i < t ∧ t ≤ u (i+1)
  let R := fun t => (range n).filter fun i => u i ≤ t ∧ t < u (i+1)
  have hl (t) : (L t).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨_,a,b⟩ := mem_filter.mp hi
    obtain ⟨_,c,d⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (c.not_ge (b.trans (hu h)))
    · exact h
    exact False.elim (a.not_ge (d.trans (hu h)))
  have hr (t) : (R t).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨_,a,b⟩ := mem_filter.mp hi
    obtain ⟨_,c,d⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (b.not_ge ((hu h).trans c))
    · exact h
    exact False.elim (d.not_ge ((hu h).trans a))
  apply le_trans _ (show (E.biUnion fun t => L t ∪ R t).card ≤ E.card * 2 from
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun t _ =>
      (card_union_le _ _).trans (Nat.add_le_add (hl t) (hr t))))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  have neq : u i ≠ u (i+1) := fun h => hp (by rw [h])
  have hh : ¬ ∀ t ∈ Set.Icc (u i) (u (i+1)), t ∉ E :=
    fun h => hp (hc _ _ (hu (Nat.le_succ _)) h)
  push Not at hh
  obtain ⟨t,⟨a,b⟩,ht⟩ := hh
  refine mem_biUnion.mpr ⟨t,ht,mem_union.mpr ?_⟩
  rcases a.eq_or_lt with h|h
  · exact .inr (mem_filter.mpr ⟨hi,a,b.lt_of_ne (fun e => neq (h.trans e))⟩)
  exact .inl (mem_filter.mpr ⟨hi,h,b⟩)

theorem samples (S : Finset Point) :
    ∃ v : ℕ → Point, Set.InjOn v ↑(range S.card) ∧
      (∀ i < S.card, v i ∈ S) ∧ (∀ p ∈ S, ∃ i < S.card, v i = p) ∧
      Monotone (fun i => (v i).1) := by
  by_cases hs : S.Nonempty
  · have sep : Wiring.Separates S Prod.fst Prod.snd :=
      fun _ _ _ _ a b => Prod.ext a b
    obtain ⟨v,h⟩ := sep.indexed hs
    let k := fun i => min i (S.card-1)
    have hn := card_pos.mpr hs
    have eq (i) (hi : i < S.card) : k i = i := min_eq_left (by omega)
    have low (i) : k i < S.card := by unfold k; omega
    refine ⟨fun i => v (k i),?_,fun i _ => h.inside _ (low i),?_,?_⟩
    · intro i hi j hj he
      have a := mem_range.mp hi
      have b := mem_range.mp hj
      change v (k i) = v (k j) at he
      rw [eq i a,eq j b] at he
      have f := h.order i a j b
      have g := h.order j b i a
      rw [he] at f g
      simp [Wiring.Before] at f g
      omega
    · intro p hp
      obtain ⟨i,hi,e⟩ := h.onto p hp
      exact ⟨i,hi,by change v (k i) = p; rw [eq i hi,e]⟩
    · intro i j hij
      change (v (k i)).1 ≤ (v (k j)).1
      rcases (min_le_min_right (S.card-1) hij).eq_or_lt with he|he
      · exact (congrArg (fun a => (v a).1) he).le
      exact ((h.order _ (low i) _ (low j)).mpr he).elim le_of_lt (fun a => a.1.le)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ => (0,0),by simp,by simp,by simp,monotone_const⟩

/-- At most three tracks per support and 66 changes per ordered pair. -/
theorem branch_goal : BranchGoal := by
  intro S F hs
  have graph (X) (hx : X ∈ F) := realize (hs X hx)
  choose G hg using graph
  obtain ⟨v,hv,hmem,honto,hmono⟩ := samples S
  obtain ⟨b,hb⟩ := (S.image Prod.snd).exists_le
  obtain ⟨a,ha⟩ := (S.image fun p => -p.2).exists_le
  have box (p) (hp : p ∈ S) : p.2 ∈ Set.Icc (-a) b :=
    ⟨neg_le.mp (ha _ (mem_image_of_mem _ hp)),hb _ (mem_image_of_mem _ hp)⟩
  let C := range (F.card * 3)
  let label := fun c : ℕ => if hc : c/3 < F.card then
      (F.equivFin.symm ⟨c/3,hc⟩).val else ∅
  have valid (c) (hc : c ∈ C) : label c ∈ F := by
    have ht := mem_range.mp hc
    have e : c/3 < F.card := by omega
    unfold label
    rw [dite_eq_left e]
    exact Subtype.property _
  let height := fun (t c : ℕ) => if h : label c ∈ F then
      (G (label c) h).toFibre.slot (-a) b (c%3) (v t).1 else 0
  have ht (t c) (hc : c ∈ C) :
      height t c = (G (label c) (valid c hc)).toFibre.slot (-a) b (c%3) (v t).1 := by
    unfold height
    rw [dite_eq_left (valid c hc)]
  refine ⟨⟨C,by unfold C; rw [card_range]; omega,label,valid,v,hv,height,fun t => (v t).2,
    ?_,?_,?_⟩⟩
  · intro t h c hc he
    rw [ht t c hc] at he
    have eq := hg (label c) (valid c hc)
    unfold Realizes at eq
    have hm := hmem t h
    exact eq.symm ▸ mem_filter.mpr ⟨hm,Fibre.sound (box _ hm).2 he⟩
  · intro X hx p hp
    have hm := (hs X hx).sub hp
    obtain ⟨t,ht',e⟩ := honto p hm
    have hp' : (G X hx).f p.1 p.2 = 0 := by
      have eq := hg X hx
      unfold Realizes at eq
      rw [eq] at hp
      exact (mem_filter.mp hp).2
    obtain ⟨k,hk,hval⟩ := (G X hx).toFibre.represents
      ((G X hx).toFibre.mem.mpr ⟨box p hm,hp'⟩)
    let i := F.equivFin ⟨X,hx⟩
    let c := i.val * 3 + k
    have hi := i.isLt
    have hc : c ∈ C := mem_range.mpr (by unfold c; omega)
    have div : c/3 = i.val := by unfold c; omega
    have mod : c%3 = k := by unfold c; omega
    have el : label c = X := by
      unfold label
      rw [dite_eq_left (show c/3 < F.card by omega)]
      have ei : (⟨c/3,by omega⟩ : Fin F.card) = i := Fin.ext div
      rw [ei]
      exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨X,hx⟩)
    refine ⟨c,hc,el,t,ht',e,?_⟩
    rw [ht t c hc,e,mod]
    have ge : G (label c) (valid c hc) = G X hx := by congr
    rwa [ge]
  · intro c hc d hd n
    have same : label d = label c → G (label d) (valid d hd) = G (label c) (valid c hc) :=
      fun e => by congr
    obtain ⟨E,he,hcmp⟩ := comparison (hg _ (valid d hd)) (hg _ (valid c hc)) same
      (-a) b (d%3) (c%3) ((d:ℝ) < c)
    have hle := change_bound _ hmono _ E hcmp n
    apply le_trans _ (hle.trans (by omega : E.card * 2 ≤ 1000))
    apply card_le_card
    intro i hi
    simp only [mem_filter,Wiring.Before,ht _ c hc,ht _ d hd] at hi
    exact mem_filter.mpr hi

theorem incidence : IncidenceGoal :=
  incidence_of_orders (orders_of_branches branch_goal)

theorem conditional_three (conics : ConicGoal) (pencils : PencilGoal) (grids : GridGoal) :
    Statement := conditional_C conics incidence pencils grids

#print axioms branch_goal
#print axioms incidence
#print axioms conditional_three
end Orchard.RealRows.TheoremC
