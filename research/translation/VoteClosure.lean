import research.translation.CrossVotes
import research.translation.CommonStep
import Orchard.StarProjection
import Orchard.RestoreUpper
import Mathlib.Tactic.LinearCombination

/-!
Propagation from small real charts. Every construction below the geometry
section uses only the original exact-triple table. No coordinates or labels
are needed to specify a proof of parallelism or an enlargement.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Gluing
open ProjectiveCubic (Curve Pt star label group_model asGroup medial)
open Votes (Ballot)

variable {S U V A : Finset Point} {a b c d e f x y z w t r : Point}

/-- The asserted relation is b-a = d-c. The third point of a bridge
must already be known. In particular a pending point cannot certify itself. -/
inductive Parallel (S U : Finset Point) : Point → Point → Point → Point → Prop where
  | refl {a b : Point} : a ∈ U → b ∈ U → Parallel S U a b a b
  | bridge {a b c d t : Point} : a ∈ U → b ∈ U → c ∈ U → d ∈ U → t ∈ U →
      Regular S a d t → Regular S b c t → Parallel S U a b c d
  | symm {a b c d : Point} : Parallel S U a b c d → Parallel S U c d a b
  | trans {a b c d e f : Point} : Parallel S U a b c d → Parallel S U c d e f → Parallel S U a b e f
  | exchange {a b c d : Point} : Parallel S U a b c d → Parallel S U a c b d
  | compose {a b c d e f : Point} : Parallel S U a b d e → Parallel S U b c e f → Parallel S U a c d f

theorem Parallel.ends (h : Parallel S U a b c d) : a ∈ U ∧ b ∈ U ∧ c ∈ U ∧ d ∈ U := by
  induction h <;> tauto

theorem Parallel.mono (h : Parallel S U a b c d) (hu : U ⊆ V) : Parallel S V a b c d := by
  induction h with
  | refl ha hb => exact .refl (hu ha) (hu hb)
  | bridge ha hb hc hd ht h₁ h₂ => exact .bridge (hu ha) (hu hb) (hu hc) (hu hd) (hu ht) h₁ h₂
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | exchange _ h => exact h.exchange
  | compose _ _ h k => exact h.compose k

theorem ballot (h : Ballot S U a b x z w) : Parallel S U a b z w := by
  obtain ⟨ha,hb,hx,hz,hw,y,hy,t,ht,r,hr,h₁,h₂,h₃,h₄⟩ := h
  exact (Parallel.bridge ha hb hy hx ht h₁ h₂.swap_last).trans
    (.bridge hy hx hz hw hr h₄.swap_last h₃)

/-- A new point must be the common third point on two distinct secants
whose endpoint pairs have already been shown to have equal sums. -/
def Join (S U : Finset Point) (w : Point) : Prop :=
  ∃ a b c d, Parallel S U a b c d ∧ Regular S a d w ∧ Regular S b c w ∧ a ≠ b ∧ a ≠ c

/-- Stop just before accepting the last product. The final pair y,r lies
inside U, but the candidate w need not. -/
structure OpenVote (S U : Finset Point) (a b x z y t r w : Point) : Prop where
  ma : a ∈ U
  mb : b ∈ U
  mx : x ∈ U
  mz : z ∈ U
  my : y ∈ U
  mt : t ∈ U
  mr : r ∈ U
  first : Regular S a x t
  second : Regular S b t y
  third : Regular S x z r
  last : Regular S y r w

variable {x' y' t' r' : Point}

theorem two_votes (h : Parallel S U a b c d)
    (p : OpenVote S U a b x z y t r w) (q : OpenVote S U c d x' z y' t' r' w)
    (hne : y ≠ y') (hs : y ≠ r') : Join S U w := by
  have i := Parallel.bridge p.ma p.mb p.my p.mx p.mt p.first p.second.swap_last
  have j := Parallel.bridge q.ma q.mb q.my q.mx q.mt q.first q.second.swap_last
  have k := ((i.symm.trans h).trans j).exchange
  have l := Parallel.bridge p.mx q.mx q.mr p.mr p.mz p.third.swap_last q.third.swap_last
  exact ⟨_,_,_,_,k.trans l,p.last,q.last,hne,hs⟩

-- Derivations may add an entire parallel round using only the previous set.
inductive Grown (S A : Finset Point) : Finset Point → Prop where
  | start : Grown S A A
  | patch {U : Finset Point} {D : Run} {p : Point} : Grown S A U → D.Valid S p →
      10 ≤ (U ∩ D.region p).card → Grown S A (U ∪ D.region p)
  | step {U V : Finset Point} : Grown S A U → U ⊆ V → (∀ w ∈ V, w ∉ U → Join S U w) → Grown S A V

section Geometry
variable {G : Type*} [AddCommGroup G] {W : Finset Point} {κ : G} {g : Point → G}

theorem Parallel.sound (h : Parallel S U a b c d) (hm : GroupModel W κ g) (hu : U ⊆ W) :
    g a + g d = g b + g c := by
  induction h with
  | refl _ _ => abel
  | bridge ha hb hc hd ht h₁ h₂ =>
    exact add_right_cancel ((h₁.sum hm (hu ha) (hu hd) (hu ht)).trans
      (h₂.sum hm (hu hb) (hu hc) (hu ht)).symm)
  | symm _ h => rw [add_comm,← h,add_comm]
  | trans _ _ h k => linear_combination (norm := abel) h + k
  | exchange _ h => rw [h,add_comm]
  | compose _ _ h k => linear_combination (norm := abel) h + k

end Geometry

variable {C : Curve}

theorem chord_meet (o : Pt C)
    (ha : a ∈ smoothSet S C.F) (hb : b ∈ smoothSet S C.F)
    (hc : c ∈ smoothSet S C.F) (hd : d ∈ smoothSet S C.F)
    (h₁ : Regular S a d w) (h₂ : Regular S b c w) (hne : a ≠ b) (hs : a ≠ c)
    (he : star (label o a) (label o d) = star (label o b) (label o c)) :
    w ∈ smoothSet S C.F := by
  by_contra hw
  let v := star (label o a) (label o d)
  have h := (ProjectiveCubic.triple_star (label o a) (label o d)).line
  have k := (ProjectiveCubic.triple_star (label o b) (label o c)).line
  rw [← he] at k
  rw [ProjectiveCubic.label_rep o ha, ProjectiveCubic.label_rep o hd] at h
  rw [ProjectiveCubic.label_rep o hb, ProjectiveCubic.label_rep o hc] at k
  have eq := Homogeneous.chord_unique v.normal.valid
    (ProjectiveCubic.exterior_independent (mem_sdiff.mpr ⟨h₁.r_mem,hw⟩) v)
    h₁.pq h₂.pq (show w ∈ line a d from h₁.col) (show w ∈ line b c from h₂.col) h k
  have hh : a ∈ line b c := eq ▸ left_mem_line a d
  exact (h₂.mem_iff h₁.p_mem |>.mp hh).elim hne (fun h => h.elim hs h₁.pr)

theorem Join.sound (h : Join S U w) (o : Pt C) (hu : U ⊆ smoothSet S C.F) :
    w ∈ smoothSet S C.F := by
  obtain ⟨a,b,c,d,h,h₁,h₂,hne,hs⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := h.ends
  let _ := asGroup o (medial C)
  apply chord_meet o (hu ha) (hu hb) (hu hc) (hu hd) h₁ h₂ hne hs
  rw [← ProjectiveCubic.completion o (medial C) (label o a) (label o d),
    ← ProjectiveCubic.completion o (medial C) (label o b) (label o c),
    h.sound (group_model o (medial C) S) hu]

theorem patch_sound {D : Run} {p : Point} (hd : D.Valid S p)
    (hn : 10 ≤ (U ∩ D.region p).card) (hu : U ⊆ smoothSet S C.F) :
    D.region p ⊆ smoothSet S C.F := by
  obtain ⟨G,hg,ha,hb⟩ := hd.row_equation
  have hg' : ∀ x ∈ D.region p, ZeroAt G x := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hg.2.2 _ hx
    simp only [Run.rows,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    exacts [hg.2.1,ha,hb]
  let B := U ∩ D.region p
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < B.card by unfold B; omega)
  have hsub : B ⊆ smoothSet S C.F := inter_subset_left.trans hu
  have hF : Supports q B C.F := ⟨C.full,(mem_smoothSet.mp (hsub hq)).2.1,
    fun _ hx => (mem_smoothSet.mp (hsub hx)).2.1⟩
  have hG : Supports q B G := ⟨hg.1,hg' _ (mem_inter.mp hq).2,
    fun _ hx => hg' _ (mem_inter.mp hx).2⟩
  have ht := hF.transfer C.noLine (hsub.trans (smoothSet_subset _ _)) hn hG (q := p) hg.2.1
  exact hd.row_smooth ⟨C.full,ht,fun x hx =>
    hF.transfer C.noLine (hsub.trans (smoothSet_subset _ _)) hn hG (hg.2.2 x hx)⟩ C.noLine

theorem Grown.sound (h : Grown S A U) (o : Pt C) (ha : A ⊆ smoothSet S C.F) :
    U ⊆ smoothSet S C.F := by
  induction h with
  | start => exact ha
  | patch _ hd hn ih => exact union_subset ih (patch_sound hd hn ih)
  | @step U V _ _ he ih =>
    intro w hw
    by_cases h : w ∈ U
    · exact ih h
    exact (he w hw h).sound o ih

theorem Join.mono (h : Join S U w) (hu : U ⊆ V) : Join S V w := by
  obtain ⟨a,b,c,d,h,k⟩ := h
  exact ⟨a,b,c,d,h.mono hu,k⟩

-- A branch can replay every construction whose starting region it contains.
theorem Grown.replay {A B : Finset Point} (hu : Grown S A U) (hb : B ⊆ U)
    (hv : Grown S B V) : Grown S A (U ∪ V) := by
  induction hv with
  | start => rwa [union_eq_left.mpr hb]
  | @patch W E x _ he hn ih =>
    rw [← union_assoc]
    exact ih.patch he (hn.trans (card_le_card (inter_subset_inter subset_union_right (Subset.refl _))))
  | @step W W' _ hw hj ih =>
    apply ih.step (union_subset_union (Subset.refl _) hw)
    intro w h hn
    have hn' := not_or.mp (mt mem_union.mpr hn)
    exact (hj w ((mem_union.mp h).resolve_left hn'.1) hn'.2).mono subset_union_right

-- Branches with a common initial seed can always be merged.
theorem Grown.base (h : Grown S A U) : A ⊆ U := by
  induction h with
  | start => exact Subset.refl _
  | patch _ _ _ ih => exact ih.trans subset_union_left
  | step _ h _ ih => exact ih.trans h

theorem Grown.merge (h : Grown S A U) (k : Grown S A V) : Grown S A (U ∪ V) := by
  exact h.replay h.base k

-- A local nondegeneracy test; high lines elsewhere are allowed.
structure Seed (S : Finset Point) (p : Point) (d : Run) : Prop where
  valid : d.Valid S p
  support : ∃ C : Curve, d.region p ⊆ smoothSet S C.F

variable {p : Point} {D : Run}

private theorem rich_side {B : Finset Point} (h : StripPath S p B)
    {l m : Set Point} (hm : IsLine m)
    (ht : ∀ x ∈ B, x ∈ l ∨ x ∈ m) : 5 ≤ (pointsOn S l).card := by
  have hs := h.size
  by_cases hb : 4 ≤ (pointsOn S m).card
  · have hh := h.pair_bound (Subset.refl B) l (by
      intro x hx y hy g
      by_cases e : x ∈ l
      · exact Or.inl e
      exact Or.inr ((ht y hy).resolve_right
        (g.swap.swap_last.avoids hm hb ((ht x hx).resolve_left e))))
    omega
  have hi : B ⊆ pointsOn S l ∪ pointsOn S m := by
    intro t ht'
    have hts := (mem_erase.mp (h.subset ht')).2
    exact mem_union.mpr ((ht t ht').imp (fun e => mem_pointsOn.mpr ⟨hts,e⟩)
      (fun e => mem_pointsOn.mpr ⟨hts,e⟩))
  have := (card_le_card hi).trans (card_union_le _ _)
  omega

theorem Seed.of_clean (valid : D.Valid S p) (clean : p ∉ highPoints S)
    (first : D.q 0 ∉ richPoints S) (second : D.r 0 ∉ richPoints S) : Seed S p D := by
  refine ⟨valid,?_⟩
  have hi : 0 < D.m := by have := valid.five; omega
  have g := valid.central 0 hi
  rcases valid.path.classify with ⟨F,hf,hl⟩|ht|⟨_,_,_,hh,_⟩|⟨_,_,_,l,hl,hr,_,hit⟩
  · exact ⟨⟨F,hf.1,hl⟩,valid.row_smooth hf hl⟩
  · obtain ⟨l,m,hl,hm,ht'⟩ := ht
    rcases ht' _ (Run.q_mem hi) with e|e
    · exact (first (rich_mem hl (rich_side valid.path hm ht') g.q_mem e)).elim
    · exact (first (rich_mem hm (rich_side valid.path hl
        (fun x hx => (ht' x hx).symm)) g.q_mem e)).elim
  · exact (clean hh).elim
  · rcases hit _ (Run.q_mem hi) _ (Run.r_mem hi) g with e|e
    · exact (first (rich_mem hl hr g.q_mem e)).elim
    · exact (second (rich_mem hl hr g.r_mem e)).elim

theorem Seed.cover (h : Seed S p D) (hk : Grown S (D.region p) U) :
    ∃ C : Curve, ∃ _o : Pt C, U ⊆ smoothSet S C.F := by
  obtain ⟨C,hC⟩ := h.support
  have hp := (mem_smoothSet.mp (hC (mem_union_right _ (show p ∈ D.rows p by
    simp [Run.rows])))).2
  let o : Pt C := ProjectiveCubic.affinePoint C p hp.1 hp.2
  exact ⟨C,o,hk.sound o hC⟩

-- No target or chart has to capture a majority; compatibility propagates
-- along arbitrary derived paths, including between independent branches.
theorem global_shift (h : Seed S p D) (hk : Grown S (D.region p) U)
    (ha : a ∈ U) (hb : b ∈ U) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T a = b ∧
      ∀ c d, Parallel S U a b c d → T c = d := by
  obtain ⟨C,o,hC⟩ := h.cover hk
  let _ := asGroup o (medial C)
  have hm := group_model o (medial C) S
  obtain ⟨T,hT,ht⟩ := Votes.extend hm (smoothSet_subset S C.F) (label o b - label o a)
  refine ⟨T,hT,ht _ (hC ha) _ (hC hb) (by abel),?_⟩
  intro c d e
  apply ht _ (hC e.ends.2.2.1) _ (hC e.ends.2.2.2)
  have i := e.sound hm hC
  calc
    label o d = label o a + label o d - label o a := by abel
    _ = _ := by rw [i]; abel

theorem unique {w' : Point} (h : Seed S p D) (hk : Grown S (D.region p) U)
    (h₁ : Parallel S U a b z w) (h₂ : Parallel S U a b z w') : w = w' := by
  obtain ⟨T,_,_,ht⟩ := global_shift h hk h₁.ends.1 h₁.ends.2.1
  exact (ht z w h₁).symm.trans (ht z w' h₂)

theorem upper (h : Seed S p D) (hk : Grown S (D.region p) U)
    (hn : 70 ≤ U.card) (he : 4*S.card + 14 ≤ 5*U.card) :
    triples S ≤ formula S.card := by
  obtain ⟨C,_,hC⟩ := h.cover hk
  have := card_le_card hC
  apply Orchard.quarter_cubic_upper C.full C.noLine (by omega)
  rw [card_sdiff_of_subset (smoothSet_subset S _)]
  omega

-- A seed for one step is already present on either string of the original run.
theorem Seed.first_step (h : Seed S p D) {i : ℕ} (hi : i+1 < D.m) :
    Parallel S (D.region p) D.u p (D.q i) (D.q (i+1)) := by
  exact .bridge (mem_union_right _ (by simp [Run.rows]))
    (mem_union_right _ (by simp [Run.rows]))
    (mem_union_left _ (Run.q_mem (by omega))) (mem_union_left _ (Run.q_mem hi))
    (mem_union_left _ (Run.r_mem (by omega))) (h.valid.plus i hi) (h.valid.central i (by omega))

-- Independent branches may only prescribe one image per point.
theorem branches {w' : Point} (h : Seed S p D) (hu : Grown S (D.region p) U)
    (hv : Grown S (D.region p) V) (h₁ : Parallel S U a b z w)
    (h₂ : Parallel S V a b z w') : w = w' :=
  unique h (hu.merge hv) (h₁.mono subset_union_left) (h₂.mono subset_union_right)

-- Agreement of three distinct sources suffices, regardless of the number
-- of abstentions. Each terminal secant can account for at most two sources.
def pending (S U : Finset Point) (a b z w : Point) :=
  U.filter fun x => ∃ y t r, OpenVote S U a b x z y t r w

private theorem open_inj (u : OpenVote S U a b x z y t r w)
    (v : OpenVote S U a b x' z y' t' r' w) (he : y = y') : x = x' := by
  subst y'
  obtain rfl := u.second.swap_last.unique v.second.swap_last
  exact u.first.swap_last.unique v.first.swap_last

theorem three_sources (h : 3 ≤ (pending S U a b z w).card) : Join S U w := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending S U a b z w).card by omega)
  obtain ⟨y,t,r,u⟩ := (mem_filter.mp hx).2
  have hi : ∀ i ∈ pending S U a b z w, ∃ v s q, OpenVote S U a b i z v s q w :=
    fun _ h => (mem_filter.mp h).2
  choose! v s q hv using hi
  by_contra hn
  have he : (pending S U a b z w).image v ⊆ {y,r} := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_cases e : v i = y
    · exact mem_insert.mpr (.inl e)
    by_cases e' : v i = r
    · exact mem_insert.mpr (.inr (mem_singleton.mpr e'))
    exact (hn (two_votes (.refl u.ma u.mb) (hv i hi) u e e')).elim
  have hj : Set.InjOn v ↑(pending S U a b z w) :=
    fun _ hx _ hy e => open_inj (hv _ hx) (hv _ hy) e
  have hb := (card_le_card he).trans (card_insert_le y {r})
  rw [card_image_of_injOn hj,card_singleton] at hb
  omega

theorem pending_edge (h : 3 ≤ (pending S U a b z w).card) :
    Parallel S (insert w U) a b z w := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending S U a b z w).card by omega)
  obtain ⟨y,t,r,u⟩ := (mem_filter.mp hx).2
  have i : U ⊆ insert w U := subset_insert _ _
  exact ballot ⟨i u.ma,i u.mb,i u.mx,i u.mz,mem_insert_self _ _,_,i u.my,_,i u.mt,_,i u.mr,
    u.first,u.second,u.third,u.last⟩

theorem pending_unique {w' : Point} (h : Seed S p D) (hu : Grown S (D.region p) U)
    (h₁ : 3 ≤ (pending S U a b z w).card)
    (h₂ : 3 ≤ (pending S U a b z w').card) : w = w' := by
  have add (v : Point) (hh : 3 ≤ (pending S U a b z v).card) :
      Grown S (D.region p) (insert v U) := by
    apply hu.step (subset_insert _ _)
    intro x hx hn
    obtain rfl := (mem_insert.mp hx).resolve_right hn
    exact three_sources hh
  exact branches h (add w h₁) (add w' h₂) (pending_edge h₁) (pending_edge h₂)

#print axioms branches
#print axioms three_sources
#print axioms pending_unique
#print axioms two_votes
#print axioms Join.sound
#print axioms Grown.merge
#print axioms global_shift
#print axioms unique
#print axioms upper

end Orchard.RealRows.Gluing
