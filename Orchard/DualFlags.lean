import Orchard.DualFrontier
import Orchard.SweepGate

/-!
# Ordered triangle sides and successive turns

An ordered pair (p,x) specifies the central side and the side crossed
at the chosen endpoint. The other side y is unique. The next pair is
(x,u), where u is the third original at the intersection of x and y.
Reading this rule backwards is unambiguous.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

abbrev Mark := Finset Point × Point × Point

def flags (S : Finset Point) : Finset Mark :=
  ((chambers S) ×ˢ S ×ˢ S).filter fun f => Tri S f.1 ∧
    f.2.1 ∈ sides S f.1 ∧ f.2.2 ∈ sides S f.1 ∧ f.2.1 ≠ f.2.2

def Pass (S : Finset Point) (f g : Mark) : Prop :=
  g.1 = flip f.1 f.2.2 ∧ g.2.1 = f.2.2 ∧
  ∃ y, Face S f.1 f.2.1 f.2.2 y ∧ Regular S f.2.2 y g.2.2

def predecessors (S : Finset Point) (T : Finset Mark) :=
  (flags S).filter fun f => ∃ g ∈ T, Pass S f g

def entering (S : Finset Point) (T : Finset (Finset Point)) :=
  (flags S).filter fun f => flip f.1 f.2.2 ∈ T

variable {S A B : Finset Point} {p x y u z : Point} {f g f' : Mark}

theorem mem_flags : (A,p,x) ∈ flags S ↔
    Tri S A ∧ p ∈ sides S A ∧ x ∈ sides S A ∧ p ≠ x := by
  rw [flags,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_product.mpr ⟨h.1.1,mem_product.mpr
    ⟨sides_subset _ _ h.2.1,sides_subset _ _ h.2.2.1⟩⟩,h⟩⟩

theorem Face.flag (h : Face S A p x y) : (A,p,x) ∈ flags S :=
  mem_flags.mpr ⟨h.tri,h.first,h.second,h.pq⟩

theorem flag_face (h : (A,p,x) ∈ flags S) : ∃ y, Face S A p x y := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp h
  obtain ⟨y,hy,hyp,hyx,_⟩ := ht.third hp hx hpx
  exact ⟨y,ht,hp,hx,hy,hpx,hyp.symm,hyx.symm⟩

theorem Pass.injective (h : Pass S f g) (h' : Pass S f' g) : f = f' := by
  rcases f with ⟨A,p,x⟩
  rcases f' with ⟨B,q,t⟩
  rcases g with ⟨C,r,u⟩
  obtain ⟨he,hx,y,hf,hr⟩ := h
  obtain ⟨he',hx',z,hf',hr'⟩ := h'
  change r = x at hx
  change r = t at hx'
  subst x t
  change C = flip A r at he
  change C = flip B r at he'
  have hAB := congrArg (fun D => flip D r) (he.symm.trans he')
  simp only [flip_flip] at hAB
  subst B
  have hyz : y = z := hr.swap_last.unique hr'.swap_last
  subst z
  have heq : p = q := hf.tri.unique hf.second hf.third hf.qr hf.first hf.pq hf.pr
    hf'.first hf'.pq hf'.pr
  subst q
  rfl

theorem predecessors_le (S : Finset Point) (T : Finset Mark) :
    (predecessors S T).card ≤ T.card := by
  have hall (f : Mark) : ∃ g, f ∈ predecessors S T → g ∈ T ∧ Pass S f g := by
    by_cases hf : f ∈ predecessors S T
    · obtain ⟨g,hg,h⟩ := (mem_filter.mp hf).2
      exact ⟨g,fun _ => ⟨hg,h⟩⟩
    · exact ⟨f,fun h => (hf h).elim⟩
  let k := fun f => Classical.choose (hall f)
  apply card_le_card_of_injOn k
  · exact fun f hf => (Classical.choose_spec (hall f) hf).1
  intro f hf g hg he
  have h : Pass S f (k f) := (Classical.choose_spec (hall f) hf).2
  have h' : Pass S g (k g) := (Classical.choose_spec (hall g) hg).2
  rw [he] at h
  exact h.injective h'

/-- The second crossing reads the next two sides in the reverse
    direction. Regularity of the outer triangle suffices. -/
theorem next_turn (hb : Tri S B) (hx : x ∈ sides S B) (hu : u ∈ sides S B)
    (hr : Regular S x y u) (hc : Good S (flip B u))
    (hz : z ∈ sides S (flip B u)) (hzu : z ≠ u) (hzy : z ≠ y) :
    Pass S (B,x,u) (flip B u,u,z) := by
  have hu' := flip_side hu
  obtain ⟨t,ht⟩ := Regular.third (sides_subset _ _ hu') (sides_subset _ _ hz)
    hzu.symm (hc.2 _ hu' _ hz hzu.symm)
  have ht' := hc.1.rotate hu' hz ht
  rw [flip_flip] at ht'
  have hxt : x ≠ t := by
    rintro rfl
    exact hzy (ht.swap_last.unique hr.swap_last.swap)
  exact ⟨rfl,rfl,t,⟨hb,hx,hu,ht',hr.pr,hxt,ht.pr⟩,ht.swap_last⟩

end Orchard.Dual

#print axioms Orchard.Dual.Pass.injective
#print axioms Orchard.Dual.predecessors_le
#print axioms Orchard.Dual.next_turn
