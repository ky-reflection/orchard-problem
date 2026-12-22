import Orchard.ArcRules
import Orchard.ArcSplit

/-!
# The common label is strictly inside the arc

The endpoint fibres are ordered by cardinality. A triple on the
arc containing one endpoint and one more named label uses each
named label once. An omitted point cannot pair into the interval
with both endpoint fibres.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ a b c e f x y z : G} {A U I O X Y T L : Finset G}
  {ψ : G → ℝ} {w : OrchardFibre.Frame}

def arcForbidden (κ x : G) (X I : Finset G) : Prop :=
  ∀ y ∈ X, ∀ z ∈ I, y+z+x=κ → False

structure ArcInner (κ : G) (A I O X Y T L : Finset G) : Prop
    extends ArcSplit A I O (X ∪ Y) T L where
  ordered : X.card ≤ Y.card
  separate : Disjoint X Y
  xx : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ I, x+y+z=κ → False
  yy : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ I, x+y+z=κ → False
  xy : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ I, x+y+z=κ → z ∈ T
  xt : ∀ x ∈ X, ∀ y ∈ T, ∀ z ∈ I, x+y+z=κ → z ∈ Y
  yt : ∀ x ∈ Y, ∀ y ∈ T, ∀ z ∈ I, x+y+z=κ → z ∈ X
  outside_t : ∀ x ∈ O, arcForbidden κ x T I
  exclusive : ∀ x ∈ O, arcForbidden κ x X I ∨ arcForbidden κ x Y I

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
include h hc

theorem same_forbidden (he : ψ a < ψ c ∧ ψ c < ψ b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a)
    (hx : x ∈ arcFibre U ψ e) (hy : y ∈ arcFibre U ψ e)
    (hz : z ∈ arcInside U ψ a b) (hs : x+y+z=κ) : False := by
  obtain ⟨h₁,h₂,h₃⟩ : e ∈ arcInside U ψ a b ∧ f ∈ arcInside U ψ a b ∧
      ψ e + ψ f = ψ a + ψ b := by
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.cover h.left,h.cover h.right,rfl⟩
    exact ⟨h.cover h.right,h.cover h.left,add_comm _ _⟩
  have ht := h.endpoint_sum hc hx h₃ h₂ (fibre_inside h₁ hy) hz hs
  have hy' := (mem_arcFibre.mp hy).2
  obtain ⟨_,hz₁,hz₂⟩ := mem_arcInside.mp hz
  rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [he,ht,hy',hz₁,hz₂]

theorem inner (he : ψ a < ψ c ∧ ψ c < ψ b)
    (hef : e = a ∧ f = b ∨ e = b ∧ f = a)
    (hsize : (arcFibre U ψ e).card ≤ (arcFibre U ψ f).card) :
    let I := arcInside U ψ a b
    let X := arcFibre U ψ e
    let Y := arcFibre U ψ f
    let T := arcFibre U ψ c
    ArcInner κ A I (A \ I) X Y T (I \ (X ∪ Y ∪ T)) := by
  intro I X Y T
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ : e ∈ I ∧ f ∈ I ∧ ψ e ≠ ψ f ∧
      ψ e ≠ ψ c ∧ ψ f ≠ ψ c ∧ ψ e + ψ f = ψ a + ψ b := by
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.cover h.left,h.cover h.right,h.ordered.ne,he.1.ne,he.2.ne',rfl⟩
    exact ⟨h.cover h.right,h.cover h.left,h.ordered.ne',he.2.ne',he.1.ne,add_comm _ _⟩
  have hc' := (mem_arcCommon.mp hc).1
  refine ⟨⟨h.inside_subset,rfl,union_subset (fibre_inside h₁) (fibre_inside h₂),
    fibre_inside hc',disjoint_union_left.mpr ⟨fibre_disjoint h₄,fibre_disjoint h₅⟩,rfl⟩,
    hsize,fibre_disjoint h₃,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hx _ hy _ hz hs => h.same_forbidden hc he hef hx hy hz hs
  · have hfe : f=a ∧ e=b ∨ f=b ∧ e=a := by
      rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      exact .inl ⟨rfl,rfl⟩
    exact fun _ hx _ hy _ hz hs => h.same_forbidden hc he hfe hx hy hz hs
  · intro x hx y hy z hz hs
    obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
    obtain ⟨hy,hy'⟩ := mem_arcFibre.mp hy
    exact h.label_fibre hc hx hy (h.inside_subset hz) hs hc' (by rw [hx',hy',h₆])
  · intro x hx y hy z hz hs
    obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
    obtain ⟨hy,hy'⟩ := mem_arcFibre.mp hy
    exact h.label_fibre hc hx hy (h.inside_subset hz) hs h₂ (by linarith only [h₆,hx',hy'])
  · intro x hx y hy z hz hs
    obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
    obtain ⟨hy,hy'⟩ := mem_arcFibre.mp hy
    exact h.label_fibre hc hx hy (h.inside_subset hz) hs h₁ (by linarith only [h₆,hx',hy'])
  · intro x hx y hy z hz hs
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact hn (h.common_partner hc hy hz hx hs).1
  intro x hx
  by_cases hn : arcForbidden κ x X I
  · exact Or.inl hn
  right
  intro y hy z hz hs
  apply hn
  intro u hu v hv ht
  rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.outside_exclusive hc hx hu hy hv hz ht hs
  exact h.outside_exclusive hc hx hy hu hz hv hs ht

end ArcWindow

namespace ArcInner

variable (p : ArcInner κ A I O X Y T L)
include p

theorem intermediate (hx : x ∈ X ∪ Y) (hy : y ∈ L) (hz : z ∈ I) (he : x+y+z=κ) : z ∈ L := by
  have he' : x+z+y=κ := by rw [add_right_comm,he]
  have he'' : z+x+y=κ := by rw [add_comm z x,he']
  have hy' := p.other hy
  have hn := (mem_sdiff.mp (p.rest ▸ hy : y ∈ I \ (X ∪ Y ∪ T))).2
  rcases p.locate hz with hz'|hz'
  · exfalso
    rcases mem_union.mp hx with hx|hx <;> rcases hz' with hz'|hz'
    · rcases mem_union.mp hz' with hz'|hz'
      · exact p.xx _ hx _ hz' _ hy' he'
      exact hn (mem_union_right _ (p.xy _ hx _ hz' _ hy' he'))
    · exact hn (mem_union_left _ (mem_union_right _ (p.xt _ hx _ hz' _ hy' he')))
    · rcases mem_union.mp hz' with hz'|hz'
      · exact hn (mem_union_right _ (p.xy _ hz' _ hx _ hy' he''))
      exact p.yy _ hx _ hz' _ hy' he'
    exact hn (mem_union_left _ (mem_union_left _ (p.yt _ hx _ hz' _ hy' he')))
  exact hz'

end ArcInner
end Orchard

#print axioms Orchard.ArcWindow.same_forbidden
#print axioms Orchard.ArcWindow.inner
#print axioms Orchard.ArcInner.intermediate
