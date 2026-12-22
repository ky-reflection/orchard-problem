import research.translation.GBins

/-! A simultaneous finite interval partition. The index at a direction
counts membership transitions witnessed in its closed prefix. No choice
of a covering strip or ordering of ties is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

variable {A T : Finset Point} {f : Point → ℝ}

theorem Noncrossing.reverse (h : Noncrossing A T f) : Noncrossing A (A \ T) f := by
  intro q hq r hr u hu v hv a b c d
  have hu' : u ∈ T := by_contra fun e => c (mem_sdiff.mpr ⟨hu,e⟩)
  have hv' : v ∈ T := by_contra fun e => d (mem_sdiff.mpr ⟨hv,e⟩)
  obtain ⟨le,he⟩ := h u hu v hv q hq r hr hu' hv' (mem_sdiff.mp a).2 (mem_sdiff.mp b).2
  exact ⟨by unfold Rechart.sep at *; convert le using 1; ring,he.symm⟩

def exited (A T : Finset Point) (f : Point → ℝ) (s : ℝ) :=
  ∃ q ∈ A, ∃ u ∈ A, q ∈ T ∧ u ∉ T ∧ f q < f u ∧ f u ≤ s

private theorem first_exit (h : Noncrossing A T f) {q u} (hq : q ∈ A) (hu : u ∈ A)
    (a : q ∈ T) (b : u ∉ T) (e : f q ≤ f u) :
    ¬ exited A T f (f q) ∧ exited A T f (f u) := by
  have l := e.lt_of_ne (h _ hq _ hq _ hu _ hu a a b b).2
  refine ⟨?_,q,hq,u,hu,a,b,l,le_rfl⟩
  rintro ⟨r,hr,v,hv,c,d,lt,le⟩
  have s := h _ hr _ hq _ hv _ hu c a d b
  have m := le.lt_of_ne (h _ hq _ hq _ hv _ hv a a d d).2.symm
  exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr lt)
      (sub_pos.mpr ((lt.trans m).trans l)))
    (mul_neg_of_neg_of_pos (sub_neg.mpr m) (sub_pos.mpr l))).not_ge s.1

def cuts (A : Finset Point) (F : Finset (Finset Point)) (f : Point → ℝ) (s : ℝ) :=
  F.filter fun T => exited A T f s

theorem cuts_mono (A F f) : Monotone (cuts A F f) := by
  intro x y h T ht
  obtain ⟨ht,q,hq,u,hu,a,b,e,l⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,q,hq,u,hu,a,b,e,l.trans h⟩

private theorem cut_strict {F : Finset (Finset Point)} (h : Noncrossing A T f)
    (ht : T ∈ F) {q u} (hq : q ∈ A) (hu : u ∈ A) (a : q ∈ T) (b : u ∉ T) (e : f q ≤ f u) :
    (cuts A F f (f q)).card < (cuts A F f (f u)).card := by
  obtain ⟨n,k⟩ := first_exit h hq hu a b e
  exact card_lt_card ⟨cuts_mono A F f e,fun sub =>
    n (mem_filter.mp (sub (mem_filter.mpr ⟨ht,k⟩))).2⟩

/-- Fibres of a monotone natural-valued index are disjoint intervals;
there are at most 2 |F| + 1 of them, and coverage is constant on each. -/
theorem partition (A : Finset Point) (F : Finset (Finset Point)) (f : Point → ℝ)
    (h : ∀ T ∈ F, Noncrossing A T f) :
    ∃ b : ℝ → ℕ, Monotone b ∧ (∀ x, b x ≤ 2*F.card) ∧
      ∀ x ∈ A, ∀ y ∈ A, b (f x) = b (f y) → ∀ T ∈ F, (x ∈ T ↔ y ∈ T) := by
  let G := F.image fun T => A \ T
  let b := fun s => (cuts A F f s).card + (cuts A G f s).card
  have one (x) (hx : x ∈ A) (y) (hy : y ∈ A) (e : b (f x) = b (f y))
      (T) (ht : T ∈ F) (a : x ∈ T) : y ∈ T := by
    by_contra n
    unfold b at e
    rcases le_total (f x) (f y) with l|l
    · have := cut_strict (h _ ht) ht hx hy a n l
      have := card_le_card (cuts_mono A G f l)
      omega
    have kt : A \ T ∈ G := mem_image_of_mem _ ht
    have := cut_strict (h _ ht).reverse kt hy hx (mem_sdiff.mpr ⟨hy,n⟩)
      (fun e => (mem_sdiff.mp e).2 a) l
    have := card_le_card (cuts_mono A F f l)
    omega
  refine ⟨b,fun _ _ e => Nat.add_le_add (card_le_card (cuts_mono A F f e))
    (card_le_card (cuts_mono A G f e)),?_,?_⟩
  · intro x
    have h1 : (cuts A F f x).card ≤ F.card := card_filter_le _ _
    have h2 : (cuts A G f x).card ≤ F.card := (card_filter_le _ _).trans card_image_le
    unfold b
    omega
  exact fun x hx y hy e T ht => ⟨one x hx y hy e T ht,one y hy x hx e.symm T ht⟩

#print axioms partition

end FrameGrid
end Orchard.RealRows.TheoremC
