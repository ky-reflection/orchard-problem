import research.translation.CChordChart

/-! Adjacency transport without splitting the real parameter at a pole.
Two matched neighbours of the image detect separation by the image chord. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Chords

def Next (T : Finset Point) (f : Point → ℝ) (x y : Point) :=
  f x < f y ∧ ∀ t ∈ T, f x < f t → f y ≤ f t

structure Windows (T : Finset Point) (f : Point → ℝ) where
  W : Finset Point
  sub : W ⊆ T
  size : T.card ≤ W.card + 2
  L : Point → Point
  R : Point → Point
  left : ∀ x ∈ W, L x ∈ T ∧ Next T f (L x) x
  right : ∀ x ∈ W, R x ∈ T ∧ Next T f x (R x)
  inj : Set.InjOn f ↑T

variable {T : Finset Point} {f : Point → ℝ} {x y : Point}

theorem windows (hne : T.Nonempty) (hi : Set.InjOn f ↑T) : Nonempty (Windows T f) := by
  obtain ⟨a,ha,hlo⟩ := exists_min_image T f hne
  obtain ⟨b,hb,hhi⟩ := exists_max_image T f hne
  let W := (T.erase a).erase b
  have sub : W ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have left (x) : ∃ l, x ∈ W → l ∈ T ∧ Next T f l x := by
    by_cases h : x ∈ W
    · have ax := (hlo _ (sub h)).lt_of_ne (fun e =>
        (mem_erase.mp (mem_erase.mp h).2).1 (hi ha (sub h) e).symm)
      obtain ⟨l,hl,hm⟩ := exists_max_image (T.filter fun u => f u < f x) f
        ⟨a,mem_filter.mpr ⟨ha,ax⟩⟩
      obtain ⟨hl,he⟩ := mem_filter.mp hl
      exact ⟨l,fun _ => ⟨hl,he,fun t ht e => le_of_not_gt fun h' =>
        e.not_ge (hm t (mem_filter.mpr ⟨ht,h'⟩))⟩⟩
    exact ⟨a,fun e => (h e).elim⟩
  have right (x) : ∃ r, x ∈ W → r ∈ T ∧ Next T f x r := by
    by_cases h : x ∈ W
    · have xb := (hhi _ (sub h)).lt_of_ne (fun e => (mem_erase.mp h).1 (hi (sub h) hb e))
      obtain ⟨r,hr,hm⟩ := exists_min_image (T.filter fun u => f x < f u) f
        ⟨b,mem_filter.mpr ⟨hb,xb⟩⟩
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      exact ⟨r,fun _ => ⟨hr,he,fun t ht e => hm t (mem_filter.mpr ⟨ht,e⟩)⟩⟩
    exact ⟨b,fun e => (h e).elim⟩
  choose L hL using left
  choose R hR using right
  refine ⟨⟨W,sub,?_,L,R,hL,hR,hi⟩⟩
  unfold W
  by_cases e : b ∈ T.erase a
  · have := card_erase_add_one e
    have := card_erase_add_one ha
    omega
  rw [erase_eq_of_notMem e,card_erase_of_mem ha]
  omega

theorem Windows.left_inj (w : Windows T f) : Set.InjOn w.L ↑w.W := by
  intro x hx y hy e
  obtain ⟨_,a,b⟩ := w.left x hx
  obtain ⟨_,c,d⟩ := w.left y hy
  rw [e] at a b
  exact w.inj (w.sub hx) (w.sub hy) (le_antisymm (b _ (w.sub hy) c) (d _ (w.sub hx) a))

theorem Windows.right_inj (w : Windows T f) : Set.InjOn w.R ↑w.W := by
  intro x hx y hy e
  obtain ⟨_,a,b⟩ := w.right x hx
  obtain ⟨_,c,d⟩ := w.right y hy
  rw [e] at a b
  apply w.inj (w.sub hx) (w.sub hy)
  exact le_antisymm (le_of_not_gt fun h => a.not_ge (d x (w.sub hx) h))
    (le_of_not_gt fun h => c.not_ge (b y (w.sub hy) h))

def Adj (T : Finset Point) (f : Point → ℝ) (x y : Point) :=
  ∀ t ∈ T, 0 ≤ (f t-f x)*(f t-f y)

theorem Next.adj (e : Next T f x y) : Adj T f x y := by
  intro t ht
  rcases le_or_gt (f t) (f x) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans e.1.le))
  exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (e.2 _ ht h))

theorem Adj.symm (h : Adj T f x y) : Adj T f y x := by
  intro t ht
  rw [mul_comm]
  exact h t ht

private def den (m : Matrix) (x : ℝ) := m.a*x-m.b

private theorem den_ne {m : Matrix} {s t : ℝ} (e : m.rel s t) (hd : m.det ≠ 0) :
    den m s ≠ 0 := by
  intro h
  apply hd
  unfold den at h
  unfold Matrix.rel at e
  unfold Matrix.det
  linear_combination -m.a*e + (m.a*t-m.b)*h

private theorem transport {m : Matrix} {s t u v a b : ℝ}
    (h : m.rel s t) (k : m.rel u v) (l : m.rel a b) (ha : 0 ≤ (a-s)*(a-u)) :
    0 ≤ (b-t)*(b-v)*(den m s * den m u) := by
  have eq : (b-t)*den m s = (s-a)*den m b := by
    unfold den; unfold Matrix.rel at h l
    linear_combination l-h
  have eq' : (b-v)*den m u = (u-a)*den m b := by
    unfold den; unfold Matrix.rel at k l
    linear_combination l-k
  rw [mul_mul_mul_comm,eq,eq',← mul_mul_mul_comm]
  have he : 0 ≤ (s-a)*(u-a) := by linarith
  exact mul_nonneg he (mul_self_nonneg _)

theorem neighbour (w : Windows T f) {x' y' : Point} (hy : y ∈ w.W) (hy' : y' ∈ T)
    (ne : y ≠ y') (adj : Adj T f x x') {m : Matrix} (hd : m.det ≠ 0)
    (hx : m.rel (f x) (f y)) (hx' : m.rel (f x') (f y'))
    (hl : ∃ t ∈ T, m.rel (f t) (f (w.L y)))
    (hr : ∃ t ∈ T, m.rel (f t) (f (w.R y))) :
    y' = w.L y ∨ y' = w.R y := by
  by_contra! e
  obtain ⟨l,lh,lp⟩ := hl
  obtain ⟨r,rh,rp⟩ := hr
  have a := transport hx hx' lp (adj _ lh)
  have b := transport hx hx' rp (adj _ rh)
  have nz := mul_ne_zero (den_ne hx hd) (den_ne hx' hd)
  obtain ⟨hL,lt,hlo⟩ := w.left y hy
  obtain ⟨hR,gt,hhi⟩ := w.right y hy
  have eq : f y ≠ f y' := fun h => ne (w.inj (w.sub hy) hy' h)
  rcases eq.lt_or_gt with h|h
  · have he := (hhi y' hy' h).lt_of_ne fun p => e.2 (w.inj hR hy' p).symm
    have pos := mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr (lt.trans h))
    have neg := mul_neg_of_pos_of_neg (sub_pos.mpr gt) (sub_neg.mpr he)
    rcases nz.lt_or_gt with s|s
    · exact (mul_neg_of_pos_of_neg pos s).not_ge a
    exact (mul_neg_of_neg_of_pos neg s).not_ge b
  · have he : f y' < f (w.L y) := lt_of_not_ge fun k =>
      h.not_ge (hlo y' hy' (k.lt_of_ne fun p => e.1 (w.inj hL hy' p).symm))
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr he)
    have pos := mul_pos (sub_pos.mpr gt) (sub_pos.mpr (h.trans gt))
    rcases nz.lt_or_gt with s|s
    · exact (mul_neg_of_pos_of_neg pos s).not_ge b
    exact (mul_neg_of_neg_of_pos neg s).not_ge a

#print axioms neighbour

end Orchard.RealRows.TheoremC.Chords
