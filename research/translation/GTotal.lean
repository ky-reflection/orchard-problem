import research.translation.GLine

/-! Apply the pointwise slope-bin estimate in the two complementary
charts. All charges are for the original arrangement. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

open OrchardTail (Pivot)
variable {S A U : Finset Point} {c : ArrangementRuns S} {g : Rechart} {p : Point}
  {K L M B R : ℕ}

structure Params (K L M B R : ℕ) : Prop where
  kp : 0 < K
  lp : 0 < L
  bp : 0 < B
  short : K ≤ R*L
  width : K*K ≤ B*M
  curve : 257259456*K^2 ≤ R^3

theorem strip_bound (hc : Input S c) (hp : p ∈ S) (hg : g.good p)
    (ha : A ⊆ S.erase p) (flat : ∀ x ∈ A, g.Flat p x)
    (hf : Frame (g.image p) (A.image g.image) K L M B R)
    (T) (ht : T ∈ c.system.strips p) :
    (crowded A (g.slope p) B ∩ T).card ≤ 12*R+6 := by
  obtain ⟨F,hF⟩ := c.system.supported p hp T ht
  obtain ⟨G,hG,he⟩ := g.support hF.1
  have small : (A ∩ T).image g.image ⊆ A.image g.image := image_mono g.image inter_subset_left
  have h : Frame (g.image p) ((A ∩ T).image g.image) K L M B R :=
    ⟨hf.pivot,fun x h => hf.box _ (small h),fun x h => hf.far _ (small h),
     fun x h => hf.nonzero _ (small h),fun x h => hf.slope _ (small h),
     hf.kp,hf.lp,hf.bp,hf.short,hf.width,hf.curve⟩
  obtain ⟨E,hE,cap⟩ := support_cap h G hG (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_inter.mp hy
    exact he y (flat _ a).1 (hF.2.2 _ b))
  let X := A.filter fun y => g.image y ∈ E
  have inj : Set.InjOn g.image ↑A :=
    fun x hx y hy => g.image_inj (flat _ hx).1 (flat _ hy).1
  have hx : X.card ≤ E.card := card_le_card_of_injOn g.image
    (fun _ ht => (mem_filter.mp ht).2) (inj.mono (filter_subset _ _))
  have hm : Noncrossing A T (g.slope p) := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    exact strip_order (c.valid p hp d hd) (hc.witnessed p hp d hd).2 hg ha flat
  apply le_trans _ (show 4*X.card+6 ≤ 12*R+6 by omega)
  apply crowded_strip hm
  intro i
  apply le_trans _ (cap i)
  apply card_le_card_of_injOn g.image
  · intro x ht
    obtain ⟨ht,e⟩ := mem_filter.mp ht
    obtain ⟨ht,n⟩ := mem_sdiff.mp ht
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ ht,
      fun h => n (mem_filter.mpr ⟨(mem_inter.mp ht).1,h⟩)⟩,e⟩
  · exact inj.mono (fun _ h => (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1)

def cost (c : ArrangementRuns S) (p : Point) := (c.system.pivot p).charge.toNat

theorem far_bound (hc : Input S c) (hp : p ∈ S) (hg : g.good p)
    (ha : A ⊆ S.erase p) (flat : ∀ x ∈ A, g.Flat p x)
    (hf : Frame (g.image p) (A.image g.image) K L M B R) :
    A.card ≤ (12*R+6)*cost c p + (2*B+1)*3 := by
  let X := crowded A (g.slope p) B
  have hx : X.card ≤ (12*R+6)*cost c p := by
    have sub : X ⊆ S.erase p := (filter_subset _ _).trans ha
    have hs := OrchardLosses.total_le (c.system.strips p)
      (f := fun T => ((X ∩ T).card : ℤ)) (g := fun _ => ((12*R+6 : ℕ) : ℤ))
      (fun T ht => Int.ofNat_le.mpr (strip_bound hc hp hg ha flat hf T ht))
    rw [OrchardLosses.total_const] at hs
    have hh := c.system.charge_subset sub
    have hn := c.system.charge_nonneg p
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,cost,Int.toNat_of_nonneg hn,Pivot.charge,System.count]
    have a := (c.system.pivot p).holes_nn
    have b : (1 : ℤ) ≤ ((12*R+6 : ℕ) : ℤ) := by omega
    have h1 := mul_le_mul_of_nonneg_right b a
    have h2 := mul_nonneg (Int.natCast_nonneg (c.system.strips p).length)
      (Int.natCast_nonneg (12*R+6))
    nlinarith only [hs,hh,h1,h2]
  exact (thin A (g.slope p) B (fun x h => hf.slope _ (mem_image_of_mem _ h))).trans
    (Nat.add_le_add_right hx _)

def Sector (g : Rechart) (p : Point) (U : Finset Point) :=
  U.filter fun x => g.strip p x ≠ 0 ∧ |g.slope p x| ≤ 1

def allowance (K L M B R C : ℕ) :=
  (12*R+6)*C + (2*B+1)*3 + ((2*L+1)*((2*L+1)*(2*M+1)))*K

theorem sector_bound (hc : Input S c) (hs : U ⊆ S) (hp : p ∈ U)
    (hg : ∀ x ∈ U, g.good x) (box : ∀ x ∈ U, Box K (g.image x)) (t : Params K L M B R) :
    (Sector g p U).card ≤ allowance K L M B R (cost c p) := by
  let V := Sector g p U
  let A := V.filter fun x => ¬Near L M (g.image p) (g.image x)
  let N := V.filter fun x => Near L M (g.image p) (g.image x)
  have sub : V ⊆ U := filter_subset _ _
  have sub' : A ⊆ U := (filter_subset _ _).trans sub
  have hnear : N.card ≤ ((2*L+1)*((2*L+1)*(2*M+1)))*K := by
    apply le_trans _ (near_count (box p hp) (U.image g.image) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact box y hy) L M)
    apply card_le_card_of_injOn g.image
    · intro x hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ (sub (mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    · exact fun x hx y hy => g.image_inj (hg x (sub (mem_filter.mp hx).1)) (hg y (sub (mem_filter.mp hy).1))
  have ok (x) (hx : x ∈ A) := (mem_filter.mp (mem_filter.mp hx).1).2
  have ha : A ⊆ S.erase p := by
    intro x hx
    refine mem_erase.mpr ⟨?_,hs (sub' hx)⟩
    intro e
    exact (ok _ hx).1 (by rw [e]; simp [Rechart.strip])
  have flat (x) (hx : x ∈ A) : g.Flat p x := ⟨hg x (sub' hx),(ok x hx).1⟩
  have hf : Frame (g.image p) (A.image g.image) K L M B R := by
    refine ⟨box p hp,?_,?_,?_,?_,t.kp,t.lp,t.bp,t.short,t.width,t.curve⟩
    all_goals
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    · exact box y (sub' hy)
    · exact (mem_filter.mp hy).2
    · exact (ok _ hy).1
    · exact (ok _ hy).2
  have split : N.card+A.card=V.card := card_filter_add_card_filter_not _
  have := far_bound hc (hs hp) (hg p hp) ha flat hf
  change V.card ≤ _
  unfold allowance
  omega

theorem total_bound (hc : Input S c) (hs : U ⊆ S) (hp : p ∈ U)
    (hg : ∀ x ∈ U, g.good x) (box : ∀ x ∈ U, Box K (g.image x)) (t : Params K L M B R) :
    U.card ≤ 2*allowance K L M B R (cost c p) + 1 := by
  have sub : U.erase p ⊆ Sector g p U ∪ Sector g.swap p U := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have diff : g.strip p x ≠ 0 ∨ g.rise p x ≠ 0 := by
      by_contra! h
      exact ne (g.image_inj (hg _ hx) (hg _ hp)
        (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)))
    have h (a b : ℝ) (he : a ≠ 0 ∨ b ≠ 0) (hb : |b| ≤ |a|) : a ≠ 0 ∧ |b/a| ≤ 1 := by
      have nz : a ≠ 0 := by
        intro ha
        rw [ha,abs_zero] at hb
        exact he.elim (fun e => e ha) (fun e => (abs_pos.mpr e).not_ge hb)
      exact ⟨nz,by rw [abs_div,div_le_iff₀ (abs_pos.mpr nz),one_mul]; exact hb⟩
    rcases le_total |g.rise p x| |g.strip p x| with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h _ _ diff a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h _ _ diff.symm a⟩)
  have a := sector_bound hc hs hp hg box t
  have b := sector_bound (g := g.swap) hc hs hp hg (fun x hx => (box x hx).swap) t
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_erase_add_one hp
  omega

#print axioms total_bound

end FrameGrid
end Orchard.RealRows.TheoremC
