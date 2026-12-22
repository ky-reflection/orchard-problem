import research.translation.VoteGrowth

/-!
Pooling different seed pairs without assuming their ambient permutation.
Count each source once, even if it votes via many equivalent seeds.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Gluing
variable {S U A V : Finset Point} {p a b c d z x w w' : Point} {D : Run}

-- The output w need not belong to U. Only the preceding products must.
def pool (S U : Finset Point) (a b z w : Point) :=
  U.filter fun x => ∃ c d y t r, Parallel S U a b c d ∧ OpenVote S U c d x z y t r w

private theorem pullback {y t r : Point} (k : Parallel S U a b c d)
    (v : OpenVote S U c d x z y t r w) : Parallel S U a b y x :=
  k.trans (.bridge v.ma v.mb v.my v.mx v.mt v.first v.second.swap_last)

theorem pooled_join (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (h : 3 ≤ (pool S U a b z w).card) : Join S U w := by
  let P := pool S U a b z w
  have hv : ∀ x ∈ P, ∃ c d y t r, Parallel S U a b c d ∧ OpenVote S U c d x z y t r w :=
    fun _ he => (mem_filter.mp he).2
  choose! l m y t r hl using hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by unfold P; omega)
  have hi : Set.InjOn y ↑P := by
    intro u h₁ v h₂ he
    have i := pullback (hl u h₁).1 (hl u h₁).2
    have j := pullback (hl v h₂).1 (hl v h₂).2
    rw [he] at i
    exact unique hs hu i j
  by_contra hn
  have hsub : P.image y ⊆ {y x,r x} := by
    intro u h'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp h'
    by_cases he : y i = y x
    · exact mem_insert.mpr (.inl he)
    by_cases he' : y i = r x
    · exact mem_insert.mpr (.inr (mem_singleton.mpr he'))
    exact (hn (two_votes ((hl i hi').1.symm.trans (hl x hx).1)
      (hl i hi').2 (hl x hx).2 he he')).elim
  have hb := (card_le_card hsub).trans (card_insert_le (y x) {r x})
  rw [card_image_of_injOn hi,card_singleton] at hb
  unfold P at hb
  omega

theorem pooled_link (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (h : 3 ≤ (pool S U a b z w).card) :
    Grown S (D.region p) (insert w U) ∧ Parallel S (insert w U) a b z w := by
  have hsub : U ⊆ insert w U := subset_insert _ _
  have hj := pooled_join hs hu h
  refine ⟨hu.step hsub ?_,?_⟩
  · intro x hx hn
    obtain rfl := (mem_insert.mp hx).resolve_right hn
    exact hj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pool S U a b z w).card by omega)
  obtain ⟨c,d,y,t,r,hp,v⟩ := (mem_filter.mp hx).2
  exact (hp.mono hsub).trans (ballot ⟨hsub v.ma,hsub v.mb,hsub v.mx,hsub v.mz,
    mem_insert_self _ _,_,hsub v.my,_,hsub v.mt,_,hsub v.mr,v.first,v.second,v.third,v.last⟩)

-- No common electorate, direct agreement or common chart size is required.
theorem pooled_branches (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (hv : Grown S (D.region p) V)
    (h : 3 ≤ (pool S U a b z w).card) (k : 3 ≤ (pool S V a b z w').card) : w = w' := by
  obtain ⟨hu',hi⟩ := pooled_link hs hu h
  obtain ⟨hv',hj⟩ := pooled_link hs hv k
  exact branches hs hu' hv' hi hj

def hull (S A : Finset Point) :=
  S.filter fun x => ∃ U, Grown S A U ∧ x ∈ U

theorem within (hs : Seed S p D) (hu : Grown S (D.region p) U) :
    U ⊆ hull S (D.region p) := by
  obtain ⟨C,_,hc⟩ := hs.cover hu
  exact fun x hx => mem_filter.mpr ⟨smoothSet_subset _ _ (hc hx),_,hu,hx⟩

-- There is a single terminal closure, not a different one per update order.
theorem terminal (hs : Seed S p D) : Grown S (D.region p) (hull S (D.region p)) := by
  let P := (hull S (D.region p)).powerset.filter (Grown S (D.region p))
  have hp : P.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (within hs .start),.start⟩⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image P Finset.card hp
  have hu := (mem_filter.mp hU).2
  have he : U = hull S (D.region p) := by
    apply Subset.antisymm (within hs hu)
    intro x hx
    obtain ⟨V,hv,hx'⟩ := (mem_filter.mp hx).2
    have hm := hu.merge hv
    have hle := hmax (U ∪ V) (mem_filter.mpr ⟨mem_powerset.mpr (within hs hm),hm⟩)
    rw [eq_of_subset_of_card_le subset_union_left hle]
    exact mem_union_right _ hx'
  exact he ▸ hu

-- One T handles every local branch and every high-support next step.
theorem simultaneous (hs : Seed S p D) (ha : a ∈ D.region p) (hb : b ∈ D.region p) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T a = b ∧
      ∀ U, Grown S (D.region p) U → ∀ z w,
        (Parallel S U a b z w ∨ 3 ≤ (pool S U a b z w).card) → T z = w := by
  have hu := terminal hs
  obtain ⟨T,hT,h₀,ht⟩ := global_shift hs hu (hu.base ha) (hu.base hb)
  refine ⟨T,hT,h₀,?_⟩
  intro U hv z w h
  rcases h with he|he
  · exact ht _ _ (he.mono (within hs hv))
  obtain ⟨hh,hg⟩ := pooled_link hs hv he
  exact ht _ _ (hg.mono (within hs hh))

-- A closed cut suppresses *all* pooled votes into its complement.
theorem closed_cut (hs : Seed S p D) (hw : w ∉ hull S (D.region p)) :
    (pool S (hull S (D.region p)) a b z w).card ≤ 2 := by
  by_contra! h
  have hi := (pooled_link hs (terminal hs) h).1
  exact hw (within hs hi (mem_insert_self _ _))

#print axioms pooled_link
#print axioms pooled_branches
#print axioms terminal
#print axioms simultaneous
#print axioms closed_cut

/-- Count distinct contrary sources, without testing the final point for
membership. Sources from several seed pairs are counted only once. -/
def contrary (S U : Finset Point) (a b z w : Point) :=
  U.filter fun x => ∃ w' ≠ w, x ∈ pool S U a b z w'

private theorem endpoint {y t r : Point} (hs : Seed S p D)
    (hu : Grown S (D.region p) U) (hv : Grown S (D.region p) V)
    (he : Parallel S V a b z w) (hi : Parallel S U a b c d)
    (h : OpenVote S U c d x z y t r w') (hn : w' ≠ w) : y = w ∨ r = w := by
  obtain ⟨C,o,hC⟩ := hs.cover (hu.merge hv)
  let _ := ProjectiveCubic.asGroup o (ProjectiveCubic.medial C)
  have hm := ProjectiveCubic.group_model o (ProjectiveCubic.medial C) S
  have hp := (pullback hi h).symm.mono (show U ⊆ U ∪ V from subset_union_left)
  have hpar := hp.trans (he.mono subset_union_right)
  have hw := hC hpar.ends.2.2.2
  have hy := hC hpar.ends.1
  have hr := hC (mem_union_left _ h.mr)
  have eq := hpar.sound hm hC
  have ht := h.third.sum hm (hC hpar.ends.2.1) (hC hpar.ends.2.2.1) hr
  rw [← eq] at ht
  by_contra! hh
  have hc : Collinear y r w := by
    apply (hm.rule hy hr hw h.last.pq (Ne.symm hh.1) (Ne.symm hh.2)).mpr
    rw [← ht]
    abel
  have hmw := (mem_smoothSet.mp hw).1
  have he' := (h.last.mem_iff hmw).mp hc
  exact he'.elim (Ne.symm hh.1) (fun e => e.elim (Ne.symm hh.2) (Ne.symm hn))

-- The test does not assume the contrary outputs lie in *any* chart.
theorem dissent (hs : Seed S p D)
    (hu : Grown S (D.region p) U) (hv : Grown S (D.region p) V)
    (he : Parallel S V a b z w) : (contrary S U a b z w).card ≤ 2 := by
  have hg := hu.merge hv
  have hl := he.mono (show V ⊆ U ∪ V from subset_union_right)
  obtain ⟨T,_,_,ht⟩ := global_shift hs hg hl.ends.1 hl.ends.2.1
  let E := S.filter fun x => Regular S x z w
  have hE : E.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    exact (mem_filter.mp hi).2.swap.swap_last.unique (mem_filter.mp hj).2.swap.swap_last
  have sub : contrary S U a b z w ⊆ insert (T w) E := by
    intro x hx
    obtain ⟨v,hn,hv'⟩ := (mem_filter.mp hx).2
    obtain ⟨c,d,y,t,r,hi,h⟩ := (mem_filter.mp hv').2
    rcases endpoint hs hu hv he hi h hn with rfl|rfl
    · exact mem_insert.mpr (.inl (ht _ _ ((pullback hi h).mono subset_union_left)).symm)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨h.third.p_mem,h.third⟩))
  have := (card_le_card sub).trans (card_insert_le (T w) E)
  omega

theorem three_against_two (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (hv : Grown S (D.region p) V) (he : 3 ≤ (pool S U a b z w).card) :
    (contrary S V a b z w).card ≤ 2 := by
  obtain ⟨hk,hi⟩ := pooled_link hs hu he
  exact dissent hs hv hk hi

-- All branches are compared at once by passing to their union.
theorem global_dissent (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (he : 3 ≤ (pool S U a b z w).card) :
    (contrary S (hull S (D.region p)) a b z w).card ≤ 2 :=
  three_against_two hs hu (terminal hs) he

#print axioms dissent
#print axioms global_dissent

theorem absorb_seed {E : Run} (hs : Seed S p D) (he : E.Valid S a)
    (hn : 10 ≤ (hull S (D.region p) ∩ E.region a).card) :
    hull S (E.region a) ⊆ hull S (D.region p) := by
  have hu := (terminal hs).patch he hn
  intro x hx
  obtain ⟨V,hv,hx⟩ := (mem_filter.mp hx).2
  exact within hs (hu.replay subset_union_right hv) (mem_union_right _ hx)

theorem same_hull {E : Run} (hs : Seed S p D) (he : Seed S a E)
    (hn : 10 ≤ (D.region p ∩ E.region a).card) :
    hull S (D.region p) = hull S (E.region a) := by
  apply Subset.antisymm
  · rw [inter_comm] at hn
    exact absorb_seed he hs.valid (hn.trans
      (card_le_card (inter_subset_inter (terminal he).base (Subset.refl _))))
  exact absorb_seed hs he.valid (hn.trans
    (card_le_card (inter_subset_inter (terminal hs).base (Subset.refl _))))

/-- Each letter is a local translation specified by its own reference arrow. -/
inductive Trace (S U : Finset Point) : Point → List (Point × Point) → Point → Prop where
  | nil {x : Point} : x ∈ U → Trace S U x [] x
  | cons {x y z a b : Point} {L : List (Point × Point)} :
      Parallel S U a b x y → Trace S U y L z → Trace S U x ((a,b)::L) z

variable {L M : List (Point × Point)}

theorem Trace.sound {G : Type*} [AddCommGroup G] {W : Finset Point} {κ : G} {g : Point → G}
    (h : Trace S U x L z) (hm : GroupModel W κ g) (hu : U ⊆ W) :
    z ∈ W ∧ g z = g x + (L.map fun e => g e.2 - g e.1).sum := by
  induction h with
  | nil hx => exact ⟨hu hx,by simp⟩
  | @cons x y z a b L hp _ ih =>
    refine ⟨ih.1,?_⟩
    have he := hp.sound hm hu
    simp only [List.map_cons,List.sum_cons,ih.2]
    linear_combination (norm := abel) he

-- Only paths actually defined need agree. Arbitrary completions need not commute.
theorem permute_steps (hs : Seed S p D)
    (hu : Grown S (D.region p) U) (hv : Grown S (D.region p) V)
    (left : Trace S U x L z) (right : Trace S V x M w) (h : L.Perm M) : z = w := by
  obtain ⟨C,o,hc⟩ := hs.cover (hu.merge hv)
  let _ := ProjectiveCubic.asGroup o (ProjectiveCubic.medial C)
  have hm := ProjectiveCubic.group_model o (ProjectiveCubic.medial C) S
  obtain ⟨hz,he⟩ := left.sound hm (subset_union_left.trans hc)
  obtain ⟨hw,hf⟩ := right.sound hm (subset_union_right.trans hc)
  apply hm.inj hz hw
  rw [he,hf,(h.map fun e => ProjectiveCubic.label o e.2 - ProjectiveCubic.label o e.1).sum_eq]

#print axioms same_hull
#print axioms permute_steps

end Orchard.RealRows.Gluing
