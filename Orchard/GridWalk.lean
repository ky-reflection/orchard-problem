import Orchard.ClosedCoset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import triples.orchard_pencil_grid

/-!
# Finite walks of a pencil on a closed group grid

A direction is marked whenever it contains two distinct sites.
The two increasing roots are indexed by a Boolean. The third root
has the opposite motion by the collinear sum. Each nonterminal mark
owns the half-open displacements to the next one. Terminal marks own
only their three origins, including a possible tangent coincidence.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G α : Type*} [AddCommGroup G] [DecidableEq α]
  {κ g : G} {P : Finset G} {d : G → α} {m : α}

def gridDirections (P : Finset G) (d : G → α) : Finset α :=
  (P.offDiag.filter fun p => d p.1 = d p.2).image fun p => d p.1

omit [AddCommGroup G] in
theorem mem_gridDirections : m ∈ gridDirections P d ↔
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d x = m ∧ d y = m := by
  constructor
  · intro hm
    obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp hm
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,hne,he,hd.symm.trans he⟩
  rintro ⟨x,hx,y,hy,hne,hx',hy'⟩
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,hx'.trans hy'.symm⟩,hx'⟩

/-- Only distinct ordered pairs on the same line are used for gap readings. -/
def gridPairs (P : Finset G) (d : G → α) :=
  P.offDiag.filter fun p => d p.1 = d p.2

def gridOverlap [DecidableEq G] (P : Finset G) (d : G → α) (a b : G) :=
  (gridPairs P d).filter fun p => (p.1+a,p.2+b) ∈ gridPairs P d

def GridIntersections [DecidableEq G] (P : Finset G) (d : G → α) : Prop :=
  ∀ a b : G, ¬ (a=b ∧ a+a+a=0) → (gridOverlap P d a b).card ≤ 6

/-- The first and last directions in the occupied intervals are
allowed to be tangent. A singleton interval has no displacement. -/
structure GridWalk (P : Finset G) (d : G → α) where
  step : G
  translate : ∀ x ∈ P, x+step ∈ P ∧ x-step ∈ P
  period : ∀ n : ℕ, 0 < n → 2*n < P.card → n • step ≠ 0
  site : α → Bool → G
  point : ∀ m ∈ gridDirections P d, ∀ b, site m b ∈ P ∧ d (site m b) = m
  distinct : ∀ m ∈ gridDirections P d, site m false ≠ site m true
  last : Finset α
  subset : last ⊆ gridDirections P d
  intervals : last.card ≤ 3
  next : α → α
  next_mem : ∀ m ∈ gridDirections P d \ last, next m ∈ gridDirections P d
  next_inj : Set.InjOn next ↑(gridDirections P d \ last)
  jump : α → Bool → ℕ
  positive : ∀ m ∈ gridDirections P d \ last, ∀ b, 0 < jump m b
  advance : ∀ m ∈ gridDirections P d \ last, ∀ b,
    site (next m) b = site m b + jump m b • step

namespace GridWalk

variable (p : GridWalk P d)

def gaps := gridDirections P d \ p.last
def first := gridDirections P d \ p.gaps.image p.next
def cost (m : α) : ℕ := p.jump m false + p.jump m true

def length (m : α) (b : Option Bool) : ℕ :=
  if m ∈ p.last then 1 else b.elim (p.cost m) (p.jump m)

def position (κ : G) (m : α) (b : Option Bool) (j : ℕ) : G :=
  b.elim (κ-(p.site m false+p.site m true)-j • p.step)
    (fun i => p.site m i+j • p.step)

/-- Different open paths do not meet. At either boundary, the
decreasing path may share its origin with one increasing path. -/
def Separated (κ : G) : Prop :=
  ∀ m ∈ gridDirections P d, ∀ n ∈ gridDirections P d,
    ∀ b c : Option Bool, ∀ i < p.length m b, ∀ j < p.length n c,
    p.position κ m b i = p.position κ n c j →
    m=n ∧ ((b=c ∧ i=j) ∨ (i=0 ∧ j=0 ∧ m ∈ p.first ∪ p.last))

theorem gap_size : p.gaps.card + p.last.card = (gridDirections P d).card :=
  card_sdiff_add_card_eq_card p.subset

theorem first_size : p.first.card = p.last.card := by
  have hs : p.gaps.image p.next ⊆ gridDirections P d := by
    intro m hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact p.next_mem _ hu
  have hh := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn (show Set.InjOn p.next ↑p.gaps from p.next_inj)] at hh
  change p.first.card + p.gaps.card = _ at hh
  have := p.gap_size
  omega

theorem point_iff (hm : m ∈ gridDirections P d) {b c : Bool} :
    p.site m b = p.site m c ↔ b = c := by
  have h := p.distinct m hm
  cases b <;> cases c <;> simp [h,h.symm]

theorem position_mem (hc : CompletionClosed κ P) (hm : m ∈ gridDirections P d)
    (b : Option Bool) (j : ℕ) : p.position κ m b j ∈ P := by
  cases b with
  | none =>
    change κ-(p.site m false+p.site m true)-j • p.step ∈ P
    induction j with
    | zero =>
      rw [zero_smul,sub_zero]
      exact hc _ (p.point _ hm false).1 _ (p.point _ hm true).1
    | succ j ih =>
      rw [succ_nsmul,← sub_sub]
      exact (p.translate _ ih).2
  | some b =>
    change p.site m b+j • p.step ∈ P
    induction j with
    | zero => simpa only [zero_smul,add_zero] using (p.point _ hm b).1
    | succ j ih =>
      rw [succ_nsmul,← add_assoc]
      exact (p.translate _ ih).1

theorem pair_mem (hm : m ∈ gridDirections P d) (b : Bool) :
    (p.site m b,p.site m (!b)) ∈ gridPairs P d := by
  obtain ⟨hx,hx'⟩ := p.point _ hm b
  obtain ⟨hy,hy'⟩ := p.point _ hm (!b)
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,fun he =>
    (show b ≠ !b by cases b <;> decide) ((p.point_iff hm).mp he)⟩,hx'.trans hy'.symm⟩

end GridWalk
end Orchard

#print axioms Orchard.GridWalk.first_size
#print axioms Orchard.GridWalk.position_mem
#print axioms Orchard.GridWalk.pair_mem
