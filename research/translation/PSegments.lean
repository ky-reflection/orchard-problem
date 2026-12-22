import research.translation.TheoremC

/-! A cross-pencil overlap is counted by assigned edges. Each original
point must be assigned just once, even if two segments share an endpoint.
The two source strides are independent and may have either sign. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

structure Segments (S : Finset Point) (K : ℕ) (A B : Finset ℕ) (E : ℕ → ℕ → Prop) where
  a : Homogeneous
  b : Homogeneous
  c : Homogeneous
  nz : Homogeneous.det a b c ≠ 0
  site : ℕ × ℕ → Point
  orig : ∀ i ∈ A, ∀ j ∈ B, E i j → site (i,j) ∈ S
  unique : ∀ i ∈ A, ∀ j ∈ B, E i j → ∀ k ∈ A, ∀ l ∈ B, E k l →
    site (i,j) = site (k,l) → (i,j) = (k,l)
  x : ℕ → ℝ
  y : ℕ → ℝ
  atEdge : ∀ i ∈ A, ∀ j ∈ B, E i j →
    let p := site (i,j)
    form c p ≠ 0 ∧ form a p = x j * form c p ∧ form b p = y i * form c p
  rows : ∀ i ∈ A, ∃ u s : ℝ, s ≠ 0 ∧ ∀ j ∈ B, E i j → ∃ k : ℕ, k < K ∧ x j = u+k*s
  cols : ∀ j ∈ B, ∃ v t : ℝ, t ≠ 0 ∧ ∀ i ∈ A, E i j → ∃ l : ℕ, l < K ∧ y i = v+l*t

namespace Segments
variable {S : Finset Point} {K : ℕ} {A B : Finset ℕ} {E : ℕ → ℕ → Prop}

private def row (a c : Homogeneous) (u t : ℝ) : Homogeneous :=
  ⟨t*(a.x-u*c.x),t*(a.y-u*c.y),t*(a.z-u*c.z)⟩

private theorem row_eval (a c : Homogeneous) (u t : ℝ) (p) :
    form (row a c u t) p = t*(form a p-u*form c p) := by
  simp only [form,row]
  ring

private theorem sc_eval (c : Homogeneous) (z : ℝ) (p) :
    form (c.scale z) p = z*form c p := by
  simp only [form,Homogeneous.scale]
  ring

private theorem scale_det (a b c : Homogeneous) (u v s t : ℝ) :
    Homogeneous.det (row a c u t) (row b c v s) (c.scale (s*t)) =
      (s*t)^2 * Homogeneous.det a b c := by
  simp only [Homogeneous.det,Homogeneous.scale,row]
  ring

def edges (A B : Finset ℕ) (E : ℕ → ℕ → Prop) :=
  (A ×ˢ B).filter fun z => E z.1 z.2

theorem edges_card (A B : Finset ℕ) (E : ℕ → ℕ → Prop) :
    (edges A B E).card = Grid.mass A B E := by
  simp only [edges,Grid.mass,card_filter,sum_product]

theorem lattice (g : Segments S K A B E) (i) (hi : i ∈ A) (j) (hj : j ∈ B) :
    Lattice S K (Grid.mass (A.filter fun k => E k j) (B.filter (E i)) E) := by
  let I := A.filter fun k => E k j
  let J := B.filter (E i)
  let U := edges I J E
  have data {k l : ℕ} (h : (k,l) ∈ U) : k ∈ A ∧ l ∈ B ∧ E k l ∧ E k j ∧ E i l := by
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem_filter.mp h1
    obtain ⟨c,d⟩ := mem_filter.mp h2
    exact ⟨a,c,e,b,d⟩
  have inj : Set.InjOn g.site ↑U := by
    rintro ⟨k,l⟩ h1 ⟨m,n⟩ h2 e
    obtain ⟨a,b,h,_⟩ := data h1
    obtain ⟨c,d,f,_⟩ := data h2
    exact g.unique k a l b h m c n d f e
  obtain ⟨u,s,hs,rx⟩ := g.rows i hi
  obtain ⟨v,t,ht,cy⟩ := g.cols j hj
  refine ⟨row g.a g.c u t,row g.b g.c v s,g.c.scale (s*t),U.image g.site,?_,?_,?_,?_⟩
  · rw [scale_det]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hs ht)) g.nz
  · intro p hp
    obtain ⟨⟨k,l⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b,e,_⟩ := data h
    exact g.orig _ a _ b e
  · rw [card_image_of_injOn inj]
    exact (edges_card _ _ _).ge
  intro p hp
  obtain ⟨⟨k,l⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨a,b,e,ej,ei⟩ := data h
  obtain ⟨hc,hx,hy⟩ := g.atEdge _ a _ b e
  obtain ⟨m,hm,ex⟩ := rx _ b ei
  obtain ⟨n,hn,ey⟩ := cy _ a ej
  rw [sc_eval,row_eval,row_eval,hx,hy,ex,ey]
  refine ⟨mul_ne_zero (mul_ne_zero hs ht) hc,m,n,hm,hn,?_,?_⟩ <;> ring

theorem overlap (g : Segments S K A B E) {P : ℕ}
    (ha : A.card ≤ P) (hb : B.card ≤ P) (hz : 0 < Grid.mass A B E)
    (hk : K^5000 ≤ S.card^2502)
    (hl : S.card^9745 * (P^6)^10000 ≤ (Grid.mass A B E ^ 4)^10000) : Overlap S :=
  ⟨A,B,E,P,K,ha,hb,hz,hk,hl,fun i hi j hj _ => g.lattice i hi j hj⟩

#print axioms lattice
#print axioms overlap
end Segments
end Orchard.RealRows.TheoremC
