import research.translation.PCommon
import research.translation.GExclude

/-! Passage from two separate pencil charts to the actual integer
lattice in GridGoal. No common stride or filled rectangle is assumed. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Homogeneous (det lift)
open ProjectiveCubic (dot)

def joinRow (a b : Homogeneous) : Homogeneous :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

private theorem join_left (a b : Homogeneous) : dot (joinRow a b) a = 0 := by
  simp only [dot,joinRow]; ring

private theorem join_right (a b : Homogeneous) : dot (joinRow a b) b = 0 := by
  simp only [dot,joinRow]; ring

private theorem join_eval (a b : Homogeneous) (p : Point) :
    form (joinRow a b) p = det a b (lift p) := by
  simp only [joinRow,form,det,lift]; ring

set_option maxHeartbeats 600000 in
private theorem join_det (a b r : Homogeneous) :
    det (joinRow b r) (joinRow r a) (joinRow a b) = (det a b r)^2 := by
  simp only [det,joinRow]; ring

/-- Segments with their own local affine coordinates. The edge set
already excludes points on the join of the two pencil centres. -/
structure Crossing (S : Finset Point) (K : ℕ) (A B : Finset ℕ) (E : ℕ → ℕ → Prop) where
  h : Rechart
  v : Rechart
  site : ℕ × ℕ → Point
  orig : ∀ i ∈ A, ∀ j ∈ B, E i j → site (i,j) ∈ S
  unique : ∀ i ∈ A, ∀ j ∈ B, E i j → ∀ k ∈ A, ∀ l ∈ B, E k l →
    site (i,j) = site (k,l) → (i,j) = (k,l)
  away : ∀ i ∈ A, ∀ j ∈ B, E i j → det h.infinity v.infinity (lift (site (i,j))) ≠ 0
  rows : ∀ i ∈ A, ∃ a u s : ℝ, s ≠ 0 ∧ ∀ j ∈ B, E i j →
    let p := site (i,j)
    h.good p ∧ (h.image p).1 = a ∧ ∃ k : ℕ, k < K ∧ h.Y p = u+k*s
  cols : ∀ j ∈ B, ∃ a u s : ℝ, s ≠ 0 ∧ ∀ i ∈ A, E i j →
    let p := site (i,j)
    v.good p ∧ (v.image p).1 = a ∧ ∃ k : ℕ, k < K ∧ v.Y p = u+k*s

namespace Crossing
variable {S : Finset Point} {K : ℕ} {A B : Finset ℕ} {E : ℕ → ℕ → Prop}

private theorem convert_segment {D : Finset ℕ} {f : ℕ → Point} {g w : Rechart}
    {a u s : ℝ} (hs : s ≠ 0)
    (h : ∀ j ∈ D, g.good (f j) ∧ (g.image (f j)).1 = a ∧
      ∃ k : ℕ, k < K ∧ g.Y (f j) = u+k*s)
    (h1 : dot w.a g.infinity = 0) (h2 : dot w.c g.infinity = 0)
    (hw : ∀ j ∈ D, w.good (f j)) :
    ∃ b v t : ℝ, t ≠ 0 ∧ ∀ j ∈ D, (w.image (f j)).1 = b ∧
      ∃ k : ℕ, k < K ∧ w.Y (f j) = v+k*t := by
  by_cases e : D.Nonempty
  · obtain ⟨i,hi⟩ := e
    obtain ⟨b,c,l,hl,htr⟩ := g.transport w h1 h2 (h i hi).1 (hw i hi)
    refine ⟨b,c+l*u,l*s,mul_ne_zero hl hs,?_⟩
    intro j hj
    obtain ⟨gj,ej,k,hk,y⟩ := h j hj
    obtain ⟨_,ex,ey⟩ := htr _ gj (ej.trans (h i hi).2.1.symm)
    exact ⟨ex,k,hk,by rw [ey,y]; ring⟩
  exact ⟨0,0,1,one_ne_zero,fun j hj => (e ⟨j,hj⟩).elim⟩

theorem common (g : Crossing S K A B E) (hz : 0 < Grid.mass A B E) :
    Nonempty (Segments S K A B E) := by
  have he := card_pos.mp ((Segments.edges_card A B E).symm ▸ hz :
    0 < (Segments.edges A B E).card)
  obtain ⟨⟨i,j⟩,hj⟩ := he
  obtain ⟨h,e⟩ := mem_filter.mp hj
  obtain ⟨hi,hj⟩ := mem_product.mp h
  let O := g.h.infinity
  let P := g.v.infinity
  let r := lift (g.site (i,j))
  let w : Rechart := ⟨joinRow P r,joinRow r O,joinRow O P,by
    rw [join_det]; exact pow_ne_zero _ (g.away _ hi _ hj e)⟩
  have good (i) (hi : i ∈ A) (j) (hj : j ∈ B) (e : E i j) : w.good (g.site (i,j)) := by
    change form (joinRow O P) _ ≠ 0
    rw [join_eval]
    exact g.away i hi j hj e
  have row (i : ℕ) : ∃ y u s : ℝ, s ≠ 0 ∧ ∀ j ∈ B, i ∈ A → E i j →
      w.Y (g.site (i,j)) = y ∧ ∃ k : ℕ, k < K ∧ (w.image (g.site (i,j))).1 = u+k*s := by
    by_cases iA : i ∈ A
    · obtain ⟨a,u,s,hs,hm⟩ := g.rows _ iA
      obtain ⟨b,v,t,ht,he⟩ := convert_segment (K := K) (D := B.filter (E i))
        (g := g.h) (w := w.swap) (a := a) (u := u) (f := fun j => g.site (i,j)) hs
        (fun j hj => hm j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
        (join_right _ _) (join_left _ _)
        (fun j hj => good _ iA j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
      exact ⟨b,v,t,ht,fun j hj _ e => he j (mem_filter.mpr ⟨hj,e⟩)⟩
    exact ⟨0,0,1,one_ne_zero,fun _ _ h => (iA h).elim⟩
  have col (j : ℕ) : ∃ x u s : ℝ, s ≠ 0 ∧ ∀ i ∈ A, j ∈ B → E i j →
      (w.image (g.site (i,j))).1 = x ∧ ∃ k : ℕ, k < K ∧ w.Y (g.site (i,j)) = u+k*s := by
    by_cases jB : j ∈ B
    · obtain ⟨a,u,s,hs,hm⟩ := g.cols _ jB
      obtain ⟨b,v,t,ht,he⟩ := convert_segment (K := K) (D := A.filter fun i => E i j)
        (g := g.v) (w := w) (a := a) (u := u) (f := fun i => g.site (i,j)) hs
        (fun i hi => hm i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
        (join_left _ _) (join_right _ _)
        (fun i hi => good i (mem_filter.mp hi).1 _ jB (mem_filter.mp hi).2)
      exact ⟨b,v,t,ht,fun i hi _ e => he i (mem_filter.mpr ⟨hi,e⟩)⟩
    exact ⟨0,0,1,one_ne_zero,fun _ _ h => (jB h).elim⟩
  choose y u s hr using row
  choose x v t hc using col
  refine ⟨⟨w.a,w.b,w.c,w.nz,g.site,g.orig,g.unique,x,y,?_,?_,?_⟩⟩
  · intro a ha b hb e
    have hw := good _ ha _ hb e
    exact ⟨hw,(div_eq_iff hw).mp ((hc b).2 a ha hb e).1,
      (div_eq_iff hw).mp ((hr a).2 b hb ha e).1⟩
  · intro a ha
    refine ⟨u a,s a,(hr a).1,?_⟩
    intro b hb e
    rw [← ((hc b).2 a ha hb e).1]
    exact ((hr a).2 b hb ha e).2
  · intro b hb
    refine ⟨v b,t b,(hc b).1,?_⟩
    intro a ha e
    rw [← ((hr a).2 b hb ha e).1]
    exact ((hc b).2 a ha hb e).2

theorem forbidden (g : Crossing S K A B E) (no : ¬ BigGrid S) {P : ℕ}
    (ha : A.card ≤ P) (hb : B.card ≤ P) (hz : 0 < Grid.mass A B E)
    (hk : K^5000 ≤ S.card^2502) :
    (Grid.mass A B E ^ 4)^10000 < S.card^9745 * (P^6)^10000 := by
  obtain ⟨w⟩ := g.common hz
  exact lt_of_not_ge fun h => no (big_grid (w.overlap ha hb hz hk h))

#print axioms common
#print axioms forbidden
end Crossing

/-- The actual overlap bound, with no grid hypothesis. -/
theorem crossing_limit : EventuallyOn (fun S _ =>
    ∀ (K P : ℕ) (A B : Finset ℕ) (E : ℕ → ℕ → Prop),
      Crossing S K A B E → A.card ≤ P → B.card ≤ P → 0 < Grid.mass A B E →
      K^5000 ≤ S.card^2502 →
      (Grid.mass A B E ^ 4)^10000 < S.card^9745 * (P^6)^10000) := by
  obtain ⟨N,h⟩ := grid_goal
  exact ⟨N,fun S c hn hd hc hl _ _ _ _ _ g => g.forbidden (h S c hn hd hc hl)⟩

#print axioms crossing_limit

/-- A cover by possibly overlapping pieces of arithmetic progressions.
No disjointness, common stride, or assignment of points to pieces is assumed. -/
def APcover (g : Rechart) (K : ℕ) (A : Finset ℕ) (U : Finset Point) :=
  ∃ a u s : ℕ → ℝ, (∀ i ∈ A, s i ≠ 0) ∧ ∀ p ∈ U, ∃ i ∈ A,
    g.good p ∧ (g.image p).1 = a i ∧ ∃ k : ℕ, k < K ∧ g.Y p = u i+k*s i

namespace APcover
variable {S U : Finset Point} {K : ℕ} {A B : Finset ℕ} {h v : Rechart}

theorem unique_site {p q : Point} (hp : h.good p) (hq : h.good q)
    (vp : v.good p) (vq : v.good q) (e : (h.image q).1 = (h.image p).1)
    (f : (v.image q).1 = (v.image p).1) (away : det h.infinity v.infinity (lift p) ≠ 0) :
    q = p := by
  let O := h.infinity
  let P := v.infinity
  let r := lift p
  let w : Rechart := ⟨joinRow P r,joinRow r O,joinRow O P,by
    rw [join_det]; exact pow_ne_zero _ away⟩
  have wp : w.good p := by
    change form (joinRow O P) _ ≠ 0
    rw [join_eval]
    exact away
  obtain ⟨_,_,_,_,x⟩ := v.transport w (join_left _ _) (join_right _ _) vp wp
  obtain ⟨_,_,_,_,y⟩ := h.transport w.swap (join_right _ _) (join_left _ _) hp wp
  exact w.image_inj (x q vq f).1 wp (Prod.ext
    ((x q vq f).2.1.trans (x p vp rfl).2.1.symm)
    ((y q hq e).2.1.trans (y p hp rfl).2.1.symm))

private theorem edge_iff {x : ℕ × ℕ} (E : ℕ → ℕ → Prop) :
    x ∈ Segments.edges A B E ↔ x ∈ A ×ˢ B ∧ E x.1 x.2 := mem_filter

theorem assign (r : APcover h K A U) (c : APcover v K B U) (sub : U ⊆ S)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0) :
    ∃ E : ℕ → ℕ → Prop, Grid.mass A B E = U.card ∧ Nonempty (Crossing S K A B E) := by
  obtain ⟨a,u,s,ns,hr⟩ := r
  obtain ⟨b,z,t,nt,hc⟩ := c
  choose! i hi ri using hr
  choose! j hj cj using hc
  let f := fun p => (i p,j p)
  have inj : Set.InjOn f ↑U := by
    intro p hp q hq eq
    have ei : i p = i q := congrArg Prod.fst eq
    have ej : j p = j q := congrArg Prod.snd eq
    exact unique_site (ri q hq).1 (ri p hp).1 (cj q hq).1 (cj p hp).1
      (by rw [(ri p hp).2.1,(ri q hq).2.1,ei])
      (by rw [(cj p hp).2.1,(cj q hq).2.1,ej]) (away _ hq)
  let E := fun m n => (m,n) ∈ U.image f
  have ed : Segments.edges A B E = U.image f := by
    ext x
    rw [edge_iff]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨hi p hp,hj p hp⟩
  have inv (x) (hx : x ∈ U.image f) : ∃ p ∈ U, f p = x := mem_image.mp hx
  choose! site hs he using inv
  refine ⟨E,by rw [← Segments.edges_card,ed,card_image_of_injOn inj],
    ⟨⟨h,v,site,fun _ _ _ _ e => sub (hs _ e),?_,fun _ _ _ _ e => away _ (hs _ e),?_,?_⟩⟩⟩
  · intro m _ n _ e k _ l _ d eq
    exact (he _ e).symm.trans ((congrArg f eq).trans (he _ d))
  · intro m hm
    refine ⟨a m,u m,s m,ns m hm,?_⟩
    intro n _ e
    have eq : i (site (m,n)) = m := congrArg Prod.fst (he _ e)
    have hr := ri _ (hs _ e)
    rw [eq] at hr
    exact hr
  · intro n hn
    refine ⟨b n,z n,t n,nt n hn,?_⟩
    intro m _ e
    have eq : j (site (m,n)) = n := congrArg Prod.snd (he _ e)
    have hc := cj _ (hs _ e)
    rw [eq] at hc
    exact hc

theorem overlap (r : APcover h K A U) (c : APcover v K B U) (sub : U ⊆ S)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0)
    {P : ℕ} (ha : A.card ≤ P) (hb : B.card ≤ P) (hz : 0 < U.card)
    (hk : K^5000 ≤ S.card^2502) (large : S.card^9745 * (P^6)^10000 ≤ (U.card^4)^10000) :
    Overlap S := by
  obtain ⟨E,e,⟨g⟩⟩ := r.assign c sub away
  rw [← e] at hz large
  obtain ⟨w⟩ := g.common hz
  exact w.overlap ha hb hz hk large

#print axioms unique_site
#print axioms assign
#print axioms overlap
end APcover
end Orchard.RealRows.TheoremC
