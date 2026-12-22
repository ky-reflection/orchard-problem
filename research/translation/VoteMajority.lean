import research.translation.VoteExistence

/-!
Vote amplification. The lower bounds count complete ballots on the
smooth set but use the *full* population as the majority denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Votes
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {S W : Finset Point} {a b x z w : Point} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {g : Point → G} {κ : G} {T : Equiv.Perm Point}

-- Unfiltered votes, in the notation of the original experiment.
def votes (S : Finset Point) (a b z w : Point) :=
  S.filter fun x => Ballot S S a b x z w

theorem Ballot.full (hs : W ⊆ S) (h : Ballot S W a b x z w) : x ∈ votes S a b z w := by
  obtain ⟨ha,hb,hx,hz,hw,y,hy,t,ht,r,hr,h⟩ := h
  exact mem_filter.mpr ⟨hs hx,hs ha,hs hb,hs hx,hs hz,hs hw,y,hs hy,t,hs ht,r,hs hr,h⟩

def miss (S W : Finset Point) (a : Point) :=
  W.filter fun x => ¬∃ y ∈ W, Regular S a x y

def pull (S W : Finset Point) (a : Point) (E : Finset Point) :=
  W.filter fun x => ∃ y ∈ E, Regular S a x y

theorem pull_le (S W : Finset Point) (a : Point) (E : Finset Point) :
    (pull S W a E).card ≤ E.card :=
  mate_bound (S := S) a fun _ h => (mem_filter.mp h).2

theorem miss_le (hs : W ⊆ S) (ha : a ∈ W) :
    (miss S W a).card ≤ 1 + defectDegree S a + (S \ W).card := by
  have sub : miss S W a ⊆ insert a (defectNeighbors S a) ∪ pull S W a (S \ W) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    by_cases he : x = a
    · exact mem_union_left _ (mem_insert.mpr (.inl he))
    by_cases hd : x ∈ defectNeighbors S a
    · exact mem_union_left _ (mem_insert_of_mem hd)
    have hc : (pointsOn S (line a x)).card = 3 := by
      by_contra hh
      exact hd ((mem_defectNeighbors (hs ha)).mpr
        (mem_defectPairs.mpr ⟨hs ha,hs hx,(Ne.symm he),hh⟩))
    obtain ⟨r,hr⟩ := Regular.third (hs ha) (hs hx) (Ne.symm he) hc
    exact mem_union_right _ (mem_filter.mpr ⟨hx,r,
      mem_sdiff.mpr ⟨hr.r_mem,fun hh => hn ⟨_,hh,hr⟩⟩,hr⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_insert_le a (defectNeighbors S a)
  have := pull_le S W a (S \ W)
  unfold defectDegree
  omega

private theorem exists_mate (hx : x ∈ W) (hn : x ∉ miss S W a) : ∃ y ∈ W, Regular S a x y :=
  by_contra fun h => hn (mem_filter.mpr ⟨hx,h⟩)

private theorem avoid {E : Finset Point} {y : Point} (hx : x ∈ W)
    (h : Regular S a x y) (hn : x ∉ pull S W a E) : y ∉ E :=
  fun hy => hn (mem_filter.mpr ⟨hx,y,hy,h⟩)

theorem many_votes (hs : W ⊆ S) (hm : GroupModel W κ g)
    (ha : a ∈ W) (hb : b ∈ W) (hz : z ∈ W) (hw : w ∈ W)
    (he : g w = g z + (g b - g a)) :
    W.card ≤ (votes S a b z w).card + (miss S W a).card + (miss S W b).card +
      (miss S W z).card + (miss S W w).card := by
  let A := miss S W a
  let B := pull S W a (miss S W b)
  let Z := miss S W z
  let D := pull S W a (pull S W b (miss S W w))
  have sub : W ⊆ votes S a b z w ∪ A ∪ B ∪ Z ∪ D := by
    intro x hx
    simp only [mem_union]
    by_cases hd : x ∈ D
    · exact .inr hd
    by_cases hZ : x ∈ Z
    · exact .inl (.inr hZ)
    by_cases hB : x ∈ B
    · exact .inl (.inl (.inr hB))
    by_cases hA : x ∈ A
    · exact .inl (.inl (.inl (.inr hA)))
    obtain ⟨t,ht,h₁⟩ := exists_mate hx hA
    obtain ⟨y,hy,h₂⟩ := exists_mate ht (avoid hx h₁ hB)
    obtain ⟨r,hr,h₃⟩ := exists_mate hx hZ
    obtain ⟨s,hs',h₄⟩ := exists_mate hy (avoid ht h₂ (avoid hx h₁ hd))
    have e₁ := h₁.sum hm ha hx ht
    have e₂ := h₂.sum hm hb ht hy
    have e₃ := h₃.sum hm hz hx hr
    have e₄ := h₄.sum hm hw hy hs'
    have eq : r = s := by
      apply hm.inj hr hs'
      calc
        g r = g s + ((g z + g x + g r) - (g w + g y + g s)) +
          ((g b + g t + g y) - (g a + g x + g t)) := by rw [he]; abel
        _ = g s := by rw [e₁,e₂,e₃,e₄]; abel
    subst s
    refine .inl (.inl (.inl (.inl (Ballot.full hs ?_))))
    exact ⟨ha,hb,hx,hz,hw,y,hy,t,ht,r,hr,h₁,h₂,h₃.swap,h₄.swap.swap_last⟩
  have := card_le_card sub
  have := card_union_le (votes S a b z w ∪ A ∪ B ∪ Z) D
  have := card_union_le (votes S a b z w ∪ A ∪ B) Z
  have := card_union_le (votes S a b z w ∪ A) B
  have := card_union_le (votes S a b z w) A
  have : B.card ≤ (miss S W b).card := pull_le _ _ _ _
  have : D.card ≤ (miss S W w).card := (pull_le _ _ _ _).trans (pull_le _ _ _ _)
  unfold A Z at *
  omega

#print axioms many_votes

-- The domain on which the shift is realized, independent of its extension.
def domain (W : Finset Point) (g : Point → G) (δ : G) :=
  W.filter fun z => ∃ w ∈ W, g w = g z + δ

theorem domain_size (hm : GroupModel W κ g) (ha : a ∈ W) (hb : b ∈ W) :
    W.card ≤ (domain W g (g b - g a)).card + (miss S W a).card + (miss S W b).card := by
  let D := domain W g (g b - g a)
  have sub : W ⊆ D ∪ pull S W b (miss S W a) ∪ miss S W b := by
    intro z hz
    by_cases h : z ∈ miss S W b
    · exact mem_union_right _ h
    by_cases h' : z ∈ pull S W b (miss S W a)
    · exact mem_union_left _ (mem_union_right _ h')
    obtain ⟨t,ht,h₁⟩ := exists_mate hz h
    obtain ⟨w,hw,h₂⟩ := exists_mate ht (avoid hz h₁ h')
    have e₁ := h₁.sum hm hb hz ht
    have e₂ := h₂.sum hm ha ht hw
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,w,hw,?_⟩))
    calc
      g w = g z + (g b - g a) + ((g a + g t + g w) - (g b + g z + g t)) := by abel
      _ = _ := by rw [e₁,e₂]; abel
  have := card_le_card sub
  have := card_union_le (D ∪ pull S W b (miss S W a)) (miss S W b)
  have := card_union_le D (pull S W b (miss S W a))
  have := pull_le S W b (miss S W a)
  unfold D at *
  omega

def major (S : Finset Point) (a b : Point) (T : Equiv.Perm Point) :=
  S.filter fun z => S.card < 2 * (votes S a b z (T z)).card

-- Every seed with small total defect degree works on almost every target.
theorem amplify (hs : W ⊆ S) (hm : GroupModel W κ g)
    (ha : a ∈ W) (hb : b ∈ W) (ht : Shift W g (g b - g a) T)
    (hd : defects S ≤ S.card) (hn : 1800 ≤ S.card) (hc : (S \ W).card ≤ 110)
    (hab : defectDegree S a + defectDegree S b ≤ 112) :
    S.card ≤ (major S a b T).card + 364 + defectDegree S a + defectDegree S b := by
  let D := domain W g (g b - g a)
  let U := D \ major S a b T
  have hwt (z : Point) (hz : z ∈ D) : T z ∈ W ∧ g (T z) = g z + (g b - g a) := by
    obtain ⟨hz',w,hw,he⟩ := mem_filter.mp hz
    rw [ht z hz' w hw he]
    exact ⟨hw,he⟩
  have hu : U ⊆ S := fun z hz => hs (mem_filter.mp (mem_sdiff.mp hz).1).1
  have htu : U.image T ⊆ S := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact hs (hwt z (mem_sdiff.mp hz).1).1
  have h₁ := miss_le hs ha
  have h₂ := miss_le hs hb
  have he := card_sdiff_of_subset hs
  have hsize := card_le_card hs
  have hl (z : Point) (hz : z ∈ U) :
      S.card ≤ 8 * (defectDegree S z + defectDegree S (T z)) := by
    obtain ⟨hz',hbad⟩ := mem_sdiff.mp hz
    have h₃ := (mem_filter.mp hz').1
    obtain ⟨h₄,hg⟩ := hwt z hz'
    have hh : 2 * (votes S a b z (T z)).card ≤ S.card :=
      le_of_not_gt fun h => hbad (mem_filter.mpr ⟨hu hz,h⟩)
    have := many_votes hs hm ha hb h₃ h₄ hg
    have := miss_le hs h₃
    have := miss_le hs h₄
    omega
  have hsum := sum_le_sum hl
  rw [sum_const,smul_eq_mul,← mul_sum,sum_add_distrib] at hsum
  have hd₁ := sum_le_sum_of_subset (f := defectDegree S) hu
  have hd₂ := sum_le_sum_of_subset (f := defectDegree S) htu
  rw [sum_image T.injective.injOn] at hd₂
  rw [sum_defectDegree] at hd₁ hd₂
  have huc : U.card ≤ 32 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card by omega)
    omega
  have := card_sdiff_add_card_inter D (major S a b T)
  have := card_le_card (inter_subset_right (s₁ := D) (s₂ := major S a b T))
  have := domain_size (S := S) hm ha hb
  unfold U D at *
  omega

#print axioms amplify

theorem area {X : Finset Point} {k : ℕ} (h : X ⊆ W) :
    mass S W X T a k ≤ W.card * W.card := by
  apply le_trans _ (Nat.mul_le_mul_right W.card (card_le_card h))
  unfold mass
  have hc (x : Point) (_ : x ∈ X) : credit S W T a k x ≤ W.card := by
    have : (targets S W T x).card ≤ W.card := card_le_card (filter_subset _ _)
    unfold credit
    split_ifs <;> omega
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hc

-- The exterior product excludes a medium curve. Only n and D are assumed.
theorem big_run (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p d, ∃ F : Form ℝ, Run.Valid d S p ∧ Supports p d.partners F ∧ F.noLine ∧
      S.card < 56*d.m ∧ (S \ smoothSet S F).card ≤ 110 := by
  obtain ⟨k,M,hk,hM,p,_,d,F,T,hv,hf,hl,_,_,_,_,_,hm,hb⟩ :=
    linear_defect (by omega : 500 ≤ S.card) hd
  have hkm : S.card < 56*d.m := by
    by_contra! hx
    nlinarith [Nat.mul_le_mul_left k hx]
  refine ⟨p,d,F,hv,hf,hl,hkm,?_⟩
  have hA := area (S := S) (T := T) (a := p) (k := k)
    (X := d.partners) (W := smoothSet S F)
    (subset_union_left.trans (hv.row_smooth hf hl))
  have lower : 110 ≤ (smoothSet S F).card := by
    by_contra! h
    have hh := Nat.mul_le_mul h.le h.le
    have hh' := Nat.mul_le_mul (show 113 ≤ k by omega) hn
    omega
  obtain ⟨hs,hL⟩ := initial (by omega : 500 ≤ S.card) hd
  obtain ⟨c,_,hc⟩ := real_budget hs hL
  have he := c.system.exterior_product hf.1 hl
  have hsum := zero_add_off S F
  have ha := smooth_add_singular S F
  have hu : (offSet S F).card < 110 := by
    by_contra! ho
    have hp := mul_nonneg (show (0:ℤ) ≤ (zeroSet S F).card-110 by omega)
      (show (0:ℤ) ≤ (offSet S F).card-110 by omega)
    have hs' : ((zeroSet S F).card:ℤ) + (offSet S F).card = S.card := by omega
    have hd' : (defects S:ℤ) ≤ S.card := by omega
    have hn' : 1800 ≤ (S.card:ℤ) := by omega
    linarith only [he,hp,hc,hs',hd',hn',Int.natCast_nonneg (highPoints S).card,
      Int.natCast_nonneg (richCost S)]
  rw [smooth_complement]
  have := singular_le_one (S := S) hl
  omega

variable {δ : G}

theorem low_pair (hs : W ⊆ S) (ht : Shift W g δ T)
    (hd : defects S ≤ S.card) {r : ℕ} (hr : 4*S.card < (r+1)*(domain W g δ).card) :
    ∃ u ∈ W, T u ∈ W ∧ g (T u) = g u + δ ∧
      defectDegree S u + defectDegree S (T u) ≤ r := by
  let D := domain W g δ
  have hw (u : Point) (hu : u ∈ D) : T u ∈ W ∧ g (T u) = g u + δ := by
    obtain ⟨h₀,v,hv,he⟩ := mem_filter.mp hu
    rw [ht u h₀ v hv he]
    exact ⟨hv,he⟩
  have hsub : D ⊆ S := (filter_subset _ _).trans hs
  have ht' : D.image T ⊆ S := image_subset_iff.mpr fun u hu => hs (hw u hu).1
  by_contra h
  have hb (u : Point) (hu : u ∈ D) : r+1 ≤ defectDegree S u + defectDegree S (T u) :=
    Nat.lt_of_not_ge fun he => h ⟨u,(mem_filter.mp hu).1,(hw u hu).1,(hw u hu).2,he⟩
  have hsum := sum_le_sum hb
  rw [sum_const,smul_eq_mul,sum_add_distrib,mul_comm] at hsum
  have h₁ := sum_le_sum_of_subset (f := defectDegree S) hsub
  have h₂ := sum_le_sum_of_subset (f := defectDegree S) ht'
  rw [sum_image T.injective.injOn] at h₂
  rw [sum_defectDegree] at h₁ h₂
  unfold D at *
  omega

theorem boost (hs : W ⊆ S) (hm : GroupModel W κ g) (ht : Shift W g δ T)
    (hd : defects S ≤ S.card) (hn : 1800 ≤ S.card) (hc : (S \ W).card ≤ 110)
    (hδ : 4*S.card < 241*(domain W g δ).card) :
    ∃ a ∈ W, T a ∈ W ∧ g (T a) = g a + δ ∧
      S.card ≤ (domain W g δ).card + 337 ∧ S.card ≤ (major S a (T a) T).card + 369 := by
  obtain ⟨u,hu,hu',he,hdeg⟩ := low_pair hs ht hd (r := 240) hδ
  have hbound (v : Point) (hv : v ∈ W) (hv' : T v ∈ W) (hg : g (T v) = g v + δ) :
      S.card ≤ (domain W g δ).card + 332 + defectDegree S v + defectDegree S (T v) := by
    have := card_sdiff_of_subset hs
    have := card_le_card hs
    have hh := domain_size (S := S) hm hv hv'
    rw [show g (T v) - g v = δ by rw [hg]; abel] at hh
    have := miss_le hs hv
    have := miss_le hs hv'
    omega
  have := hbound u hu hu' he
  obtain ⟨a,ha,ha',hg,hdeg'⟩ := low_pair hs ht hd (r := 5) (by omega)
  have ht' : Shift W g (g (T a) - g a) T := by
    rwa [show g (T a) - g a = δ by rw [hg]; abel]
  have := amplify hs hm ha ha' ht' hd hn hc (by omega)
  exact ⟨a,ha,ha',hg,by have := hbound a ha ha' hg; omega,by omega⟩

#print axioms boost
#print axioms big_run

-- Coordinates (u,z) correspond to the original comparison at (T u,z).
-- Undefined products are counted as failures as well.
def preserved (S : Finset Point) (T : Equiv.Perm Point) :=
  (S ×ˢ S).filter fun q => ∃ r, Regular S (T q.1) q.2 r ∧ Regular S q.1 (T q.2) r

theorem table_bound (hs : W ⊆ S) (hm : GroupModel W κ g) (ht : Shift W g δ T)
    (hd : defects S ≤ S.card) (hc : (S \ W).card ≤ 110)
    (hD : S.card ≤ (domain W g δ).card + 337) :
    S.card^2 ≤ (preserved S T).card + 900*S.card := by
  let D := domain W g δ
  have hw (u : Point) (hu : u ∈ D) : T u ∈ W ∧ g (T u) = g u + δ := by
    obtain ⟨h₀,v,hv,he⟩ := mem_filter.mp hu
    rw [ht u h₀ v hv he]
    exact ⟨hv,he⟩
  have hsub : D ⊆ S := (filter_subset _ _).trans hs
  have hT : D.image T ⊆ S := image_subset_iff.mpr fun u hu => hs (hw u hu).1
  let E := (D ×ˢ D).filter fun q => q.2 ∈ miss S W (T q.1)
  have hdg := sum_le_sum_of_subset (f := defectDegree S) hT
  rw [sum_image T.injective.injOn, sum_defectDegree] at hdg
  have hcard := card_le_card hsub
  have he : E.card ≤ 113*S.card := by
    have h (u : Point) (hu : u ∈ D) :
        (D.filter fun z => z ∈ miss S W (T u)).card ≤ 111 + defectDegree S (T u) := by
      have h' : D.filter (fun z => z ∈ miss S W (T u)) ⊆ miss S W (T u) :=
        fun _ hz => (mem_filter.mp hz).2
      have := (card_le_card h').trans (miss_le hs (hw u hu).1)
      omega
    have hh := sum_le_sum h
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
    unfold E
    rw [card_filter,sum_product]
    simp only [card_filter] at hh
    apply le_trans hh
    omega
  have hu : D ×ˢ D ⊆ preserved S T ∪ E ∪ E.image Prod.swap := by
    rintro ⟨u,z⟩ hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    by_cases h : z ∈ miss S W (T u)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    by_cases h' : u ∈ miss S W (T z)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(z,u),mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,h'⟩,rfl⟩)
    have hx := (mem_filter.mp h₁).1
    have hy := (mem_filter.mp h₂).1
    obtain ⟨r,hr,gr⟩ := exists_mate hy h
    obtain ⟨s,hs',gs⟩ := exists_mate hx h'
    have er := gr.sum hm (hw u h₁).1 hy hr
    have es := gs.sum hm (hw z h₂).1 hx hs'
    rw [(hw u h₁).2] at er
    rw [(hw z h₂).2,show g z + δ + g u = g u + δ + g z by abel] at es
    have eq := hm.inj hr hs' (add_left_cancel (er.trans es.symm))
    subst s
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,hs hy⟩,r,gr,gs.swap⟩))
  have hi := (card_le_card hu).trans (card_union_le _ _)
  rw [card_product] at hi
  have h₁ := card_union_le (preserved S T) E
  have h₂ : (E.image Prod.swap).card ≤ E.card := card_image_le
  change S.card ≤ D.card + 337 at hD
  nlinarith [Nat.mul_le_mul_right S.card hD, Nat.mul_le_mul_right D.card hD]

#print axioms table_bound

-- No labels, candidate permutation or cubic are inputs. Every target is
-- tested against all n original voters, without restricting to the curve.
theorem majority (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ (T : Equiv.Perm Point) (a : Point) (q : ℕ → Point) (m : ℕ),
      (∀ x ∈ S, T x ∈ S) ∧ a ∈ S ∧ T a ≠ a ∧
      S.card ≤ (major S a (T a) T).card + 369 ∧
      S.card^2 ≤ (preserved S T).card + 900*S.card ∧
      S.card < 56*m ∧ Set.InjOn q ↑(range m) ∧
      (∀ i, i < m → q i ∈ S) ∧ (∀ i, i+1 < m → T (q i) = q (i+1)) := by
  obtain ⟨p,d,F,hv,hf,hl,hsize,hc⟩ := big_run hn hd
  let C : Curve := ⟨F,hf.1,hl⟩
  have hi : d.region p ⊆ smoothSet S F := hv.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup o (medial C)
  have h : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨hv,group_model o (medial C) S,hi⟩
  let Δ := d.delta p (label o)
  obtain ⟨T,hT,ht⟩ := extend h.model (smoothSet_subset S F) Δ
  have hq (m : ℕ) (hm : m ≤ d.m) : Set.InjOn d.q ↑(range m) := by
    intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact by_contra fun hn' => hv.q_ne (by omega) (by omega) hn' he
  have hs : (range (d.m-1)).image d.q ⊆ domain (smoothSet S F) (label o) Δ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hlt : i+1 < d.m := by have := mem_range.mp hi; omega
    exact mem_filter.mpr ⟨h.first (by omega),_,h.first hlt,h.first_step hlt⟩
  have hcard := card_le_card hs
  rw [card_image_of_injOn (hq _ (by omega)),card_range] at hcard
  obtain ⟨a,ha,_,hg,hdom,hm⟩ := boost (smoothSet_subset S F) h.model ht hd hn hc (by omega)
  have he (i : ℕ) (hi : i+1 < d.m) : T (d.q i) = d.q (i+1) :=
    ht _ (h.first (by omega)) _ (h.first hi) (h.first_step hi)
  refine ⟨T,a,d.q,d.m,hT,smoothSet_subset S F ha,?_,hm,
    table_bound (smoothSet_subset S F) h.model ht hd hc hdom,hsize,hq _ le_rfl,
    fun i hi => smoothSet_subset S F (h.first hi),he⟩
  intro hfix
  rw [hfix] at hg
  have hz : Δ = 0 := add_left_cancel (hg.symm.trans (add_zero _).symm)
  have h₁ := h.first_step (i := 0) (by omega)
  change label o (d.q 1) = label o (d.q 0) + Δ at h₁
  rw [hz,add_zero] at h₁
  exact hv.q_ne (i := 1) (j := 0) (by omega) (by omega) (by decide)
    (h.model.inj (h.first (by omega)) (h.first (by omega)) h₁)

#print axioms majority

-- The acceptance rule for the first stage mentions only S, W and the seed.
def accepted (S W : Finset Point) (a b : Point) :=
  (W ×ˢ W).filter fun pair => ∃ w, Ballot S W a b pair.1 pair.2 w

theorem accepted_mass {X : Finset Point} {k : ℕ} (h : X ⊆ W) :
    mass S W X T a k ≤ (accepted S W a (T a)).card := by
  let R := fun x => W.filter fun z => ∃ w, Ballot S W a (T a) x z w
  have hr (x : Point) (_ : x ∈ X) : credit S W T a k x ≤ (R x).card := by
    unfold credit
    split_ifs with hx
    · apply le_trans (min_le_right _ _)
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,T z,
        ballot_of_cells hx (mem_filter.mp hz).2⟩
    exact Nat.zero_le _
  apply (sum_le_sum hr).trans
  apply (sum_le_sum_of_subset (f := fun x => (R x).card) h).trans
  unfold accepted R
  rw [card_filter,sum_product]
  exact le_of_eq (sum_congr rfl fun _ _ => card_filter _ _)

theorem quadratic (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ (F : Form ℝ) (a : Point) (T : Equiv.Perm Point),
      F.full ∧ F.noLine ∧ a ∈ S ∧ T a ≠ a ∧ (∀ x ∈ S, T x ∈ S) ∧
      Unanimous S (smoothSet S F) a T ∧
      S.card^2 < 224 * (accepted S (smoothSet S F) a (T a)).card ∧
      S.card < 28 * ((accepted S (smoothSet S F) a (T a)).image Prod.fst).card := by
  obtain ⟨k,M,hk,hM,p,hp,d,F,T,hv,hf,hl,hT,_,hne,_,hun,_,hb⟩ := linear_defect hn hd
  let W := smoothSet S F
  have sub : d.partners ⊆ W := subset_union_left.trans (hv.row_smooth hf hl)
  have h₀ := hb.trans (accepted_mass sub)
  have hk' : S.card < 16*k := by omega
  refine ⟨F,p,T,hf.1,hl,hp,hne,hT,hun,?_,?_⟩
  · unfold W at *
    nlinarith [Nat.mul_le_mul_right S.card hk'.le]
  let I := (accepted S W p (T p)).image Prod.fst
  have he (x : Point) (hx : x ∈ d.partners) :
      credit S W T p k x ≤ if x ∈ I then 2*k else 0 := by
    by_cases hi : x ∈ I
    · rw [ite_eq_left hi]
      unfold credit
      split_ifs <;> omega
    rw [ite_eq_right hi]
    unfold credit
    split_ifs with hg
    · have ht : targets S W T x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        exact hi (mem_image.mpr ⟨(x,z),mem_filter.mpr
          ⟨mem_product.mpr ⟨sub hx,(mem_filter.mp hz).1⟩,T z,
            ballot_of_cells hg (mem_filter.mp hz).2⟩,rfl⟩)
      simp [ht]
    omega
  have hu := hb.trans (sum_le_sum he)
  rw [← sum_filter,sum_const,smul_eq_mul] at hu
  have h₁ : d.partners.filter (fun x => x ∈ I) ⊆ I := fun _ hx => (mem_filter.mp hx).2
  have h₂ := hu.trans (Nat.mul_le_mul_right (2*k) (card_le_card h₁))
  change S.card < 28*I.card
  by_contra! h
  nlinarith [Nat.mul_le_mul_left k h]

-- Many choices of seed produce majority agreement. A long orbit is not
-- asserted for each such pair.
theorem seed_pool (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ U : Finset Point, U ⊆ S ∧ 57*S.card ≤ 57*U.card + 57*110 + 2*S.card ∧
      ∀ a ∈ U, ∀ b ∈ U, ∃ T : Equiv.Perm Point,
        (∀ x ∈ S, T x ∈ S) ∧ T a = b ∧ S.card ≤ (major S a b T).card + 476 := by
  obtain ⟨p,d,F,hv,hf,hl,_,hc⟩ := big_run hn hd
  let W := smoothSet S F
  have hs : W ⊆ S := smoothSet_subset S F
  let U := W.filter fun x => defectDegree S x ≤ 56
  have hu : U ⊆ W := filter_subset _ _
  refine ⟨U,hu.trans hs,?_,?_⟩
  · have hg (x : Point) (hx : x ∈ W \ U) : 57 ≤ defectDegree S x := by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact Nat.lt_of_not_ge fun e => h₂ (mem_filter.mpr ⟨h₁,e⟩)
    have hx := (sum_le_sum hg).trans (sum_le_sum_of_subset (f := defectDegree S)
      (sdiff_subset.trans hs))
    rw [sum_const,smul_eq_mul,sum_defectDegree,card_sdiff_of_subset hu] at hx
    change (S \ W).card ≤ 110 at hc
    rw [card_sdiff_of_subset hs] at hc
    omega
  intro a ha b hb
  let C : Curve := ⟨F,hf.1,hl⟩
  have hp := (mem_smoothSet.mp (hu ha)).2
  let o : Pt C := affinePoint C a hp.1 hp.2
  let _ := asGroup o (medial C)
  have hm := group_model o (medial C) S
  obtain ⟨T,hT,ht⟩ := extend hm hs (label o b - label o a)
  have hdg : defectDegree S a + defectDegree S b ≤ 112 :=
    Nat.add_le_add (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have := amplify hs hm (hu ha) (hu hb) ht hd hn hc hdg
  exact ⟨T,hT,ht a (hu ha) b (hu hb) (by abel),by omega⟩

#print axioms quadratic
#print axioms seed_pool

end Orchard.RealRows.Votes
