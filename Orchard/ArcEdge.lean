import Orchard.ArcRules
import Orchard.ArcSplit

/-!
# The common label is an endpoint

Either orientation is allowed. X carries the common label and Y
the other endpoint. At a pivot in X, partners in each remaining
class L or O can only complete in the same class.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ a b c e f x y z : G} {A U I O X Y L : Finset G}
  {ψ : G → ℝ} {w : OrchardFibre.Frame}

structure ArcEdge (κ : G) (A I O X Y L : Finset G) : Prop extends ArcSplit A I O X Y L where
  xx : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ A, x+y+z=κ → z ∈ Y
  xy : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ A, x+y+z=κ → z ∈ X
  xi : ∀ x ∈ X, ∀ y ∈ I, ∀ z ∈ A, x+y+z=κ → z ∈ I
  yii : ∀ x ∈ Y, ∀ y ∈ I, ∀ z ∈ I, x+y+z=κ → y ∈ X ∧ z ∈ X

theorem ArcWindow.edge (h : ArcWindow w κ A U ψ a b)
    (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a) (he : ψ c = ψ e) :
    let I := arcInside U ψ a b
    let X := arcFibre U ψ e
    let Y := arcFibre U ψ f
    ArcEdge κ A I (A \ I) X Y (I \ (X ∪ Y)) := by
  intro I X Y
  have ha : e ∈ I ∧ f ∈ I ∧ ψ e ≠ ψ f ∧ ψ e+ψ f = ψ a+ψ b := by
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.cover h.left,h.cover h.right,h.ordered.ne,rfl⟩
    exact ⟨h.cover h.right,h.cover h.left,h.ordered.ne',add_comm _ _⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
  refine ⟨⟨h.inside_subset,rfl,fibre_inside h₁,fibre_inside h₂,fibre_disjoint h₃,rfl⟩,
    ?_,?_,?_,?_⟩
  · intro x hx y hy z hz hs
    obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
    obtain ⟨hy,hy'⟩ := mem_arcFibre.mp hy
    exact h.label_fibre hc hx hy hz hs h₂ (by linarith only [hx',hy',he,h₄])
  · intro x hx y hy z hz hs
    obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
    obtain ⟨hy,hy'⟩ := mem_arcFibre.mp hy
    exact h.label_fibre hc hx hy hz hs h₁ (by linarith only [hx',hy',he,h₄])
  · intro x hx y hy z hz hs
    have hx' : x ∈ arcFibre U ψ c := by rwa [mem_arcFibre,he,← mem_arcFibre]
    exact (h.common_partner hc hx' hy hz hs).1
  intro x hx y hy z hz hs
  have ht := h.endpoint_sum hc hx ((add_comm _ _).trans h₄) h₁ hy hz hs
  obtain ⟨hy,hy₁,hy₂⟩ := mem_arcInside.mp hy
  obtain ⟨hz,hz₁,hz₂⟩ := mem_arcInside.mp hz
  refine ⟨mem_arcFibre.mpr ⟨hy,?_⟩,mem_arcFibre.mpr ⟨hz,?_⟩⟩ <;>
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [ht,he,hy₁,hy₂,hz₁,hz₂]

namespace ArcEdge

variable (p : ArcEdge κ A I O X Y L)
include p

theorem xl (hx : x ∈ X) (hy : y ∈ L) (hz : z ∈ A) (he : x+y+z=κ) : z ∈ L := by
  have hi := p.xi _ hx _ (p.other hy) _ hz he
  rw [p.rest]
  refine mem_sdiff.mpr ⟨hi,?_⟩
  intro hn
  have he' : x+z+y=κ := by rw [add_right_comm,he]
  rcases mem_union.mp hn with hn|hn
  · exact disjoint_left.mp p.yrest (p.xx _ hx _ hn _ (p.sub (p.other hy)) he') hy
  exact disjoint_left.mp p.xrest (p.xy _ hx _ hn _ (p.sub (p.other hy)) he') hy

theorem xo (hx : x ∈ X) (hy : y ∈ O) (hz : z ∈ A) (he : x+y+z=κ) : z ∈ O := by
  rw [p.outside]
  exact mem_sdiff.mpr ⟨hz,fun hi => disjoint_left.mp p.apart
    (p.xi _ hx _ hi _ (p.outer hy) (by rw [add_right_comm,he])) hy⟩

theorem repeated_success :
    arcN κ X A A ≤ 2*arcN κ Y X X + (L.card:ℤ)*L.card + (O.card:ℤ)*O.card := by
  have h₁ : arcN κ X X A ≤ arcN κ X X Y :=
    arcN_restrict fun _ hx _ hy _ hz he => ⟨hx,hy,p.xx _ hx _ hy _ hz he⟩
  have h₂ : arcN κ X Y A ≤ arcN κ X Y X :=
    arcN_restrict fun _ hx _ hy _ hz he => ⟨hx,hy,p.xy _ hx _ hy _ hz he⟩
  have h₃ : arcN κ X L A ≤ arcN κ X L L :=
    arcN_restrict fun _ hx _ hy _ hz he => ⟨hx,hy,p.xl hx hy hz he⟩
  have h₄ : arcN κ X O A ≤ arcN κ X O O :=
    arcN_restrict fun _ hx _ hy _ hz he => ⟨hx,hy,p.xo hx hy hz he⟩
  rw [arcN_flip κ X X Y,arcN_swap κ X Y] at h₁
  rw [arcN_swap κ X Y X] at h₂
  have he := p.add_boxes κ X A
  rw [arcN_swap κ Y X A,arcN_swap κ L X A,arcN_swap κ O X A,arcN_swap κ A X A] at he
  linarith only [he,h₁,h₂,h₃,h₄,arcN_right κ X L L,arcN_right κ X O O]

theorem opposite_success {V : Finset G} (hv : V ⊆ Y) :
    arcN κ V A A ≤ arcN κ V X X + 2*(V.card:ℤ)*O.card := by
  have h₁ : arcN κ V I I ≤ arcN κ V X X :=
    arcN_restrict fun _ hx _ hy _ hz he => ⟨hx,p.yii _ (hv hx) _ hy _ hz he⟩
  have h₂ := arcN_bound κ V O A
  have h₃ := arcN_bound κ V O I
  have he := arcN_split₂ κ p.apart V A
  rw [p.whole,show arcN κ V I A = arcN κ V I I + arcN κ V O I by
    rw [← p.whole,arcN_split₃ κ p.apart,arcN_flip κ V I O]] at he
  linarith only [h₁,h₂,h₃,he]

end ArcEdge
end Orchard

#print axioms Orchard.ArcWindow.edge
#print axioms Orchard.ArcEdge.repeated_success
#print axioms Orchard.ArcEdge.opposite_success
