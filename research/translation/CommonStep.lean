import Orchard.StripStep
import Orchard.StripFactors
import Orchard.RestoreUpper
import Orchard.StripRows

/-!
Common partial translations on a chain of ten points.
No ordering in a pencil, arrangement budget or group model is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.CommonStep
open OrchardPlane (Form)
variable {S : Finset Point} {q : ℕ → Point} {u p v w x y : Point} {F : Form ℝ}

def Arrow (S : Finset Point) (q : ℕ → Point) (x y : Point) : Prop :=
  ∀ i, i + 1 < 10 → ∃ t, Regular S x (q i) t ∧ Regular S y (q (i+1)) t

theorem Arrow.inj (a : Arrow S q x v) (b : Arrow S q y v) : x = y := by
  obtain ⟨t,ht,h⟩ := a 0 (by decide)
  obtain ⟨s,hs,g⟩ := b 0 (by decide)
  obtain rfl := h.unique g
  exact ht.swap.swap_last.unique hs.swap.swap_last

-- Medial on one ordered quadruple, including definedness of all six products.
def MedialAt (S : Finset Point) (a b c d : Point) : Prop :=
  ∃ e f g h t, Regular S a b e ∧ Regular S c d f ∧
    Regular S a c g ∧ Regular S b d h ∧ Regular S e f t ∧ Regular S g h t

-- For the anchor arrow a → b, write t i = a * q i = b * q (i+1).
-- If s = b * x = a * y, the nine tests have the same first and last inputs.
theorem arrow_of_medial {a b s : Point} {t : ℕ → Point}
    (h : ∀ i, i+1 < 10 → Regular S a (q i) (t i) ∧ Regular S b (q (i+1)) (t i))
    (hx : Regular S b x s) (hy : Regular S a y s)
    (hm : ∀ i, i+1 < 10 → MedialAt S b (t i) s a) : Arrow S q x y := by
  intro i hi
  obtain ⟨e,f,g,k,z,he,hf,hg,hk,hl,hr⟩ := hm i hi
  rw [he.unique (h i hi).2.swap_last,hf.unique hy.swap_last.swap] at hl
  rw [hg.unique hx.swap_last,hk.unique (h i hi).1.swap_last.swap] at hr
  exact ⟨z,hr,hl.swap⟩

-- If q j = r i, the shifted row reflects the same collision one step inward.
private theorem separate {r : ℕ → Point}
    (hc : ∀ i, i < 10 → Regular S p (q i) (r i))
    (hu : ∀ i, i+1 < 10 → Regular S u (q (i+1)) (r i))
    (i j : ℕ) (hij : i < j) (hj : j < 10) : q j ≠ r i := by
  intro he
  by_cases h : j = i+1
  · subst j
    exact (hu i hj).qr he
  have hr : r (j-1) = q (i+1) := by
    have hs := hu (j-1) (by omega)
    rw [show j-1+1 = j by omega, he] at hs
    exact hs.unique (hu i (by omega)).swap_last
  have he' : q (j-1) = r (i+1) := by
    have hs := (hc (j-1) (by omega)).swap_last
    rw [hr] at hs
    exact hs.unique (hc (i+1) (by omega))
  by_cases h' : j = i+2
  · rw [show j-1 = i+1 by omega] at he'
    exact (hc (i+1) (by omega)).qr he'
  exact separate hc hu (i+1) (j-1) (by omega) (by omega) he'
termination_by j - i

theorem make_run (hq : Set.InjOn q ↑(range 10))
    (a : Arrow S q u p) (b : Arrow S q p v) (c : Arrow S q v w) :
    ∃ r, (Run.mk 10 q r v u).Valid S p := by
  have ht (i : ℕ) (hi : i < 10) : ∃ t, Regular S p (q i) t := by
    by_cases h : i+1 < 10
    · obtain ⟨t,h₁,_⟩ := b i h
      exact ⟨t,h₁⟩
    obtain ⟨t,_,h₂⟩ := a (i-1) (by omega)
    rw [show i-1+1 = i by omega] at h₂
    exact ⟨t,h₂⟩
  choose! r hc using ht
  have hv (i : ℕ) (hi : i+1 < 10) : Regular S v (q (i+1)) (r i) := by
    obtain ⟨t,h₁,h₂⟩ := b i hi
    rwa [(hc i (by omega)).unique h₁]
  have hu (i : ℕ) (hi : i+1 < 10) : Regular S u (r (i+1)) (q i) := by
    obtain ⟨t,h₁,h₂⟩ := a i hi
    rw [(hc (i+1) hi).unique h₂]
    exact h₁.swap_last
  have hw (i : ℕ) (hi : i+2 < 10) : Regular S w (q (i+2)) (r i) := by
    obtain ⟨t,h₁,h₂⟩ := c (i+1) hi
    rwa [(hv i (by omega)).unique h₁]
  have hd (i j : ℕ) (hi : i < 10) (hj : j < 10)
      (hne : i ≠ j) (he : line p (q i) = line p (q j)) : False := by
    have hm : q j ∈ line p (q i) := he.symm ▸ right_mem_line _ _
    rcases ((hc i hi).mem_iff (hc j hj).q_mem).mp hm with e|e|e
    · exact (hc j hj).pq e.symm
    · exact hne (hq (mem_range.mpr hi) (mem_range.mpr hj) e.symm)
    rcases lt_or_gt_of_ne hne with h|h
    · exact separate hc hv i j h hj e
    have hs := hc j hj
    rw [e] at hs
    exact separate hc hv j i h hi ((hc i hi).swap_last.unique hs)
  refine ⟨r,⟨show 5 ≤ 10 by decide,hc,hd,hv,hu,?_⟩⟩
  intro i hi
  change i+4 < 10 at hi
  exact Or.inl ⟨w,hw i (by omega),hw (i+1) (by omega),hw (i+2) hi⟩

theorem on_curve_pair (hq : Set.InjOn q ↑(range 10))
    (hf : F.full) (hl : F.noLine) (hz : ∀ i, i < 10 → ZeroAt F (q i))
    (a : Arrow S q u p) (b : Arrow S q p v) (c : Arrow S q v w) :
    p ∈ smoothSet S F ∧ q 0 ∈ smoothSet S F := by
  obtain ⟨r,h⟩ := make_run hq a b c
  let d := Run.mk 10 q r v u
  change d.Valid S p at h
  obtain ⟨G,hg,_,_⟩ := h.row_equation
  let Q := (range 10).image q
  have hn : 10 ≤ Q.card := by unfold Q; rw [card_image_of_injOn hq,card_range]
  have ht : Q ⊆ S := by
    intro t h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact (h.central i (mem_range.mp hi)).q_mem
  have ht' : Q ⊆ d.partners := Finset.subset_union_left
  have hqf : Supports (q 0) Q F := by
    refine ⟨hf,hz 0 (by decide),?_⟩
    intro t h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact hz i (mem_range.mp hi)
  have hqg : Supports (q 0) Q G :=
    ⟨hg.1,hg.2.2 _ (Run.q_mem (show 0 < d.m from Nat.zero_lt_succ _)),fun t h' => hg.2.2 t (ht' h')⟩
  have h₀ := h.central 0 (show 0 < 10 by decide)
  have hp := hqf.transfer hl ht hn hqg hg.2.1
  have hr := hqf.transfer hl ht hn hqg (hg.2.2 _ (Run.r_mem (show 0 < 10 by decide)))
  exact ⟨h₀.smooth_first hl hp (hz 0 (by decide)) hr,
    h₀.swap.smooth_first hl (hz 0 (by decide)) hp hr⟩

theorem on_curve (hq : Set.InjOn q ↑(range 10))
    (hf : F.full) (hl : F.noLine) (hz : ∀ i, i < 10 → ZeroAt F (q i))
    (a : Arrow S q u p) (b : Arrow S q p v) (c : Arrow S q v w) :
    p ∈ smoothSet S F := by
  exact (on_curve_pair hq hf hl hz a b c).1

-- Counting paths in any partial injection with these arrows.
theorem count {A W : Finset Point} {f : Point → Point}
    (ha : ∀ x ∈ A, Arrow S q x (f x))
    (hw : ∀ u p v w, Arrow S q u p → Arrow S q p v → Arrow S q v w → p ∈ W) :
    3 * A.card ≤ 2 * S.card + W.card := by
  have hi : Set.InjOn f ↑A := by
    intro x hx y hy he
    have h := ha x hx
    rw [he] at h
    exact h.inj (ha y hy)
  have hs : A ⊆ S := by
    intro x hx
    obtain ⟨_,h,_⟩ := ha x hx 0 (by decide)
    exact h.p_mem
  have ht : A.image f ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨_,_,h⟩ := ha x hx 0 (by decide)
    exact h.p_mem
  let B := A ∩ A.image f
  have hb : B ⊆ A := inter_subset_left
  have h₁ := card_le_card (union_subset hs ht)
  have h₂ := card_union_add_card_inter A (A.image f)
  rw [card_image_of_injOn hi] at h₂
  have h₃ := card_le_card (union_subset hs ((image_mono f hb).trans ht))
  have h₄ := card_union_add_card_inter A (B.image f)
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr hb))] at h₄
  have hsub : A ∩ B.image f ⊆ W.image f := by
    intro v hv
    obtain ⟨hv',hv''⟩ := mem_inter.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv''
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (mem_inter.mp hp).2
    have h := ha u hu
    rw [hu'] at h
    exact mem_image.mpr ⟨p,hw u p (f p) (f (f p)) h (ha p (hb hp)) (ha _ hv'),rfl⟩
  have h₅ := (card_le_card hsub).trans card_image_le
  change (A ∪ A.image f).card + B.card = A.card + A.card at h₂
  omega

theorem capacity (hq : Set.InjOn q ↑(range 10))
    (hf : F.full) (hl : F.noLine) (hz : ∀ i, i < 10 → ZeroAt F (q i))
    {A : Finset Point} {f : Point → Point}
    (ha : ∀ x ∈ A, Arrow S q x (f x)) :
    3 * A.card ≤ 2 * S.card + (smoothSet S F).card :=
  count ha (fun _ _ _ _ => on_curve hq hf hl hz)

private theorem both_rich {T : Finset Point} (h : StripPath S p T)
    {l m : Set Point} (_hl : IsLine l) (hm : IsLine m)
    (ht : ∀ x ∈ T, x ∈ l ∨ x ∈ m) : 5 ≤ (pointsOn S l).card := by
  have hs := h.size
  by_cases hb : 4 ≤ (pointsOn S m).card
  · have hh := h.pair_bound (Subset.refl T) l (by
      intro x hx y hy g
      by_cases e : x ∈ l
      · exact Or.inl e
      exact Or.inr ((ht y hy).resolve_right
        (g.swap.swap_last.avoids hm hb ((ht x hx).resolve_left e))))
    omega
  have hi : T ⊆ pointsOn S l ∪ pointsOn S m := by
    intro t ht'
    have hts := (mem_erase.mp (h.subset ht')).2
    exact mem_union.mpr ((ht t ht').imp (fun e => mem_pointsOn.mpr ⟨hts,e⟩)
      (fun e => mem_pointsOn.mpr ⟨hts,e⟩))
  have := (card_le_card hi).trans (card_union_le _ _)
  omega

private theorem support_or_exception {d : Run} (h : d.Valid S p)
    {j : ℕ} (hj : j < d.m) (hclean : d.q j ∉ richPoints S) :
    (∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine) ∨
      p ∈ highPoints S ∨ (∃ t ∈ richPoints S, Regular S (d.q j) p t) := by
  have g := h.central j hj
  have hqj := Run.q_mem hj
  rcases h.path.classify with ⟨G,hg,hl⟩|ht|⟨_,_,_,hh,_⟩|⟨_,_,_,l,hl,hr,_,hit⟩
  · exact Or.inl ⟨G,hg,hl⟩
  · obtain ⟨l,m,hl,hm,ht'⟩ := ht
    rcases ht' _ hqj with e|e
    · exact (hclean (rich_mem hl (both_rich h.path hl hm ht') g.q_mem e)).elim
    · exact (hclean (rich_mem hm (both_rich h.path hm hl
        (fun x hx => (ht' x hx).symm)) g.q_mem e)).elim
  · exact Or.inr (Or.inl hh)
  · have hr' := (hit _ hqj _ (Run.r_mem hj) g).resolve_left
      (fun e => hclean (rich_mem hl hr g.q_mem e))
    exact Or.inr (Or.inr ⟨_,rich_mem hl hr g.r_mem hr',g.swap⟩)

-- Any three consecutive arrows witness the point after the first arrow.
def Centre (S : Finset Point) (q : ℕ → Point) (p : Point) : Prop :=
  ∃ u v w, Arrow S q u p ∧ Arrow S q p v ∧ Arrow S q v w

-- One anchor off the lines of size at least five suffices.
theorem rigidity (hq : Set.InjOn q ↑(range 10))
    {j : ℕ} (hj : j < 10) (hclean : q j ∉ richPoints S)
    (hmany : ∀ W : Finset Point,
      (∀ u p v w, Arrow S q u p → Arrow S q p v → Arrow S q v w → p ∈ W) →
      (highPoints S).card + (richPoints S).card < W.card) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ (∀ i, i < 10 → ZeroAt F (q i)) ∧
      ∀ u p v w, Arrow S q u p → Arrow S q p v → Arrow S q v w → p ∈ smoothSet S F := by
  by_contra hn
  let B := S.filter fun p => ∃ t ∈ richPoints S, Regular S (q j) p t
  have hb : B.card ≤ (richPoints S).card :=
    mate_bound (S := S) (q j) (fun _ h => (mem_filter.mp h).2)
  have hw : ∀ u p v w, Arrow S q u p → Arrow S q p v → Arrow S q v w →
      p ∈ highPoints S ∪ B := by
    intro u p v w a b c
    obtain ⟨r,h⟩ := make_run hq a b c
    let d := Run.mk 10 q r v u
    change d.Valid S p at h
    rcases support_or_exception h hj hclean with ⟨G,hg,hl⟩ | hh | ⟨t,ht,g⟩
    · have hz : ∀ i, i < 10 → ZeroAt G (q i) :=
        fun i hi => hg.2.2 _ (Run.q_mem (show i < d.m from hi))
      exact (hn ⟨G,hg.1,hl,hz,fun _ _ _ _ => on_curve hq hg.1 hl hz⟩).elim
    · exact mem_union_left _ hh
    · exact mem_union_right _ (mem_filter.mpr ⟨g.q_mem,t,ht,g⟩)
  have := hmany _ hw
  have := card_union_le (highPoints S) B
  omega

-- This form charges each centre once, even when many walks pass through it.
theorem core_upper (hq : Set.InjOn q ↑(range 10))
    {j : ℕ} (hj : j < 10) (hclean : q j ∉ richPoints S)
    {P : Finset Point} (hp : ∀ p ∈ P, Centre S q p)
    (hbig : (highPoints S).card + (richPoints S).card < P.card)
    (hsize : 70 ≤ P.card) (hfrac : 4*S.card + 14 ≤ 5*P.card) :
    triples S ≤ formula S.card := by
  have bound (W : Finset Point)
      (hw : ∀ u p v w, Arrow S q u p → Arrow S q p v → Arrow S q v w → p ∈ W) :
      P.card ≤ W.card := by
    apply card_le_card
    intro p h
    obtain ⟨u,v,w,a,b,c⟩ := hp p h
    exact hw u p v w a b c
  obtain ⟨F,hf,hl,_,hw⟩ := rigidity hq hj hclean
    (fun W h => lt_of_lt_of_le hbig (bound W h))
  have := bound _ hw
  apply Orchard.quarter_cubic_upper hf hl (by omega)
  rw [card_sdiff_of_subset (smoothSet_subset S F)]
  omega

theorem force (hq : Set.InjOn q ↑(range 10))
    {j : ℕ} (hj : j < 10) (hclean : q j ∉ richPoints S)
    {A : Finset Point} {f : Point → Point}
    (ha : ∀ x ∈ A, Arrow S q x (f x))
    (hbig : 2*S.card + (highPoints S).card + (richPoints S).card < 3*A.card) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ (∀ i, i < 10 → ZeroAt F (q i)) ∧
      3*A.card ≤ 2*S.card + (smoothSet S F).card := by
  obtain ⟨F,hf,hl,hz,hw⟩ := rigidity hq hj hclean (by
    intro W h
    have := count ha h
    omega)
  exact ⟨F,hf,hl,hz,count ha hw⟩

theorem upper (hq : Set.InjOn q ↑(range 10))
    {j : ℕ} (hj : j < 10) (hclean : q j ∉ richPoints S)
    {A : Finset Point} {f : Point → Point}
    (ha : ∀ x ∈ A, Arrow S q x (f x))
    (hbig : 2*S.card + (highPoints S).card + (richPoints S).card < 3*A.card)
    (hsize : 2*S.card + 70 ≤ 3*A.card)
    (hfrac : 14*S.card + 14 ≤ 15*A.card) :
    triples S ≤ formula S.card := by
  obtain ⟨F,hf,hl,_,hm⟩ := force hq hj hclean ha hbig
  apply Orchard.quarter_cubic_upper hf hl (by omega)
  rw [card_sdiff_of_subset (smoothSet_subset S F)]
  omega

-- Once there is a single three-step walk, internal triples must have
-- equal index sums or sums at least ten apart (when no high lines occur).
private theorem index_sum {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}
    {W : Finset Point} {d : Run} (h : Labelled S W κ g p d)
    {i j k : ℕ} (hi : i < d.m) (hj : j < d.m) (hk : k < d.m)
    (ht : Regular S (d.q i) (d.q j) (d.q k)) :
    (g (d.q 0) + g (d.q 0) + g (d.q 0)) + (i+j+k) • d.delta p g = κ := by
  have hs (t : ℕ) (hlt : t < d.m) : g (d.q t) = g (d.q 0) + t • d.delta p g := by
    simpa only [zero_add] using h.first_translate (i := 0) (t := t) (by omega)
  have he := ht.sum h.model (h.first hi) (h.first hj) (h.first hk)
  rw [hs i hi,hs j hj,hs k hk] at he
  rw [← he,add_smul,add_smul]
  abel

open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

theorem spacing (hq : Set.InjOn q ↑(range 10))
    (hh : highPoints S = ∅) (hp : Centre S q p)
    {i j k l m n gap : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hl : l < 10) (hm : m < 10) (hn : n < 10)
    (h₁ : Regular S (q i) (q j) (q k)) (h₂ : Regular S (q l) (q m) (q n))
    (hs : i+j+k+gap = l+m+n) (hgap : gap < 10) : gap = 0 := by
  obtain ⟨u,v,w,a,b,c⟩ := hp
  obtain ⟨r,h⟩ := make_run hq a b c
  let d := Run.mk 10 q r v u
  change d.Valid S p at h
  have clean {x} (hx : x ∈ richPoints S) : False := by
    have h' : x ∈ highPoints S := mem_union_right _ hx
    rw [hh] at h'
    exact notMem_empty _ h'
  obtain ⟨F,hf,hfree⟩ := (support_or_exception h hi clean).resolve_right (by
    rintro (hm' | ⟨_,ht,_⟩)
    · rw [hh] at hm'
      exact notMem_empty _ hm'
    · exact clean ht)
  let C : Curve := ⟨F,hf.1,hfree⟩
  have hu : d.region p ⊆ smoothSet S F := h.row_smooth hf hfree
  have hp' := (mem_smoothSet.mp (hu (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp'.1 hp'.2
  let _ := asGroup o (medial C)
  have model : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨h,group_model o (medial C) S,hu⟩
  have eq := add_left_cancel ((index_sum model hl hm hn h₂).trans
    (index_sum model hi hj hk h₁).symm)
  rw [← hs,add_smul] at eq
  apply model.translate_inj (show gap < d.m from hgap) (show 0 < 10 by decide)
  rw [zero_smul]
  exact add_left_cancel (eq.trans (add_zero _).symm)

end Orchard.RealRows.CommonStep

#print axioms Orchard.RealRows.CommonStep.arrow_of_medial
#print axioms Orchard.RealRows.CommonStep.spacing
#print axioms Orchard.RealRows.CommonStep.capacity
#print axioms Orchard.RealRows.CommonStep.rigidity
#print axioms Orchard.RealRows.CommonStep.core_upper
#print axioms Orchard.RealRows.CommonStep.force
#print axioms Orchard.RealRows.CommonStep.upper
