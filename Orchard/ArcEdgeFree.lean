import Orchard.ArcEdgeCount
import Orchard.ArcTriangle

/-!
# Exterior completions in the two-fibre case

When the opposite pivot exhausts the omitted set, every omitted
point has the same phase. One further success through the repeated
fibre would force an equilateral triangle and violate the character
lower bound in precisely the exceptional numerical test.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ a b c e f x y z : G} {A U I O X Y L : Finset G}
  {ψ : G → ℝ} {w : OrchardFibre.Frame} {u : ℤ}

theorem ArcEdge.exhaust (p : ArcEdge κ A I O X Y L)
    (hf : f ∈ Y) (hd : ((missingRow κ A f).card:ℤ) ≤ w.c+u)
    (hs : (O.card:ℤ) ≤ (Y.card:ℤ)-w.c-u) :
    ∀ z ∈ O, ∃ y ∈ Y, f+y+z=κ := by
  let V := Y \ missingRow κ A f
  have hv : V.image (arcRefl κ f) ⊆ O := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have ha : arcRefl κ f y ∈ A := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨p.sub (p.right hy),hh⟩)
    rcases p.left_or_right ha with hi|ho
    · exact False.elim (disjoint_left.mp p.named
        (p.yii _ hf _ (p.right hy) _ hi (arcRefl_eq _ _ _)).1 hy)
    exact ho
  have he : V.image (arcRefl κ f) = O := by
    apply eq_of_subset_of_card_le hv
    rw [card_image_of_injective _ (arcRefl_inj _ _)]
    have := card_sdiff_add_card_inter Y (missingRow κ A f)
    have := card_le_card (show Y ∩ missingRow κ A f ⊆ missingRow κ A f from inter_subset_right)
    unfold V
    omega
  intro z hz
  rw [← he] at hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact ⟨y,(mem_sdiff.mp hy).1,arcRefl_eq _ _ _⟩

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
  (hef : e = a ∧ f = b ∨ e = b ∧ f = a) (he : ψ c = ψ e)
include h hc hef he

theorem edge_product (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hs : x+y+z=κ) :
    unitAngle (ψ x)*unitAngle (ψ y)*unitAngle (ψ z) =
    unitAngle (ψ e)*unitAngle (ψ f)*unitAngle (ψ e) := by
  have hh := h.common_label hc hx hy hz hs
  have ht : ψ a+ψ b=ψ e+ψ f := by
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact add_comm _ _
  rw [ht,he] at hh
  simp only [unitAngle_add] at hh
  exact hh

theorem edge_exceptional (hd : ((missingRow κ A f).card:ℤ) ≤ w.c+u) :
    let I := arcInside U ψ a b
    let X := arcFibre U ψ e
    let Y := arcFibre U ψ f
    let O := A \ I
    let L := I \ (X ∪ Y)
    arcExceptional w O.card X.card Y.card L.card u → arcN κ X O A ≤ 0 := by
  intro I X Y O L hh
  obtain ⟨_,hl,hs,hnum⟩ := hh
  have hL : L = ∅ := card_eq_zero.mp (by omega)
  have hf : f ∈ U ∧ ψ e ≠ ψ f := by
    rcases hef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.pivots h.right,h.ordered.ne⟩
    exact ⟨h.pivots h.left,h.ordered.ne'⟩
  have p : ArcEdge κ A I O X Y L := h.edge hc hef he
  have hY : f ∈ Y := mem_arcFibre.mpr ⟨hf.1,rfl⟩
  let α := unitAngle (ψ e)
  let β := unitAngle (ψ f)
  let t := α*α/β
  have hb : β ≠ 0 := unitAngle_ne _
  have ht : β*t = α*α := mul_div_cancel₀ _ hb
  have hO (z : G) (hz : z ∈ O) : z ∈ U ∧ unitAngle (ψ z) = t := by
    obtain ⟨y,hy,hz'⟩ := p.exhaust hY hd hs z hz
    obtain ⟨hy,hψ⟩ := mem_arcFibre.mp hy
    have hu := h.closed _ hf.1 _ hy _ (p.outer hz) hz'
    have h₁ := h.edge_product hc hef he hf.1 hy hu hz'
    rw [hψ] at h₁
    change β*β*unitAngle (ψ z) = α*β*α at h₁
    refine ⟨hu,mul_left_cancel₀ hb (mul_left_cancel₀ hb ?_)⟩
    rw [ht,← mul_assoc,h₁]
    ring
  have hU : U = A := by
    refine Subset.antisymm h.subset ?_
    intro z hz
    rcases p.left_or_right hz with hz|hz
    · exact (mem_arcInside.mp hz).1
    exact (hO _ hz).1
  by_contra! hn
  unfold arcN at hn
  obtain ⟨⟨x,y⟩,hp⟩ := card_pos.mp (show 0 < (arcBox κ X O A).card by omega)
  obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
  let z := arcRefl κ x y
  have hz' : z ∈ O := p.xo hx hy hz (arcRefl_eq _ _ _)
  obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
  have heq := h.edge_product hc hef he hx (hO y hy).1 (hO z hz').1 (arcRefl_eq _ _ _)
  change unitAngle (ψ x)*unitAngle (ψ y)*unitAngle (ψ z) = α*β*α at heq
  rw [hx',(hO y hy).2,(hO z hz').2] at heq
  have ht' : t*t = α*β := by
    apply mul_left_cancel₀ (show α ≠ 0 from unitAngle_ne _)
    rw [← mul_assoc,show α*t*t = α*β*α from heq]
    ring
  obtain ⟨_,_,_,hr⟩ := h.phase_product
  rw [hU,← p.add_sum] at hr
  have hX : ∑ x ∈ X, unitAngle (ψ x) = X.card • α :=
    sum_eq_card_nsmul fun _ hx => congrArg unitAngle (mem_arcFibre.mp hx).2
  have hY' : ∑ y ∈ Y, unitAngle (ψ y) = Y.card • β :=
    sum_eq_card_nsmul fun _ hy => congrArg unitAngle (mem_arcFibre.mp hy).2
  have hO' : ∑ z ∈ O, unitAngle (ψ z) = O.card • t :=
    sum_eq_card_nsmul fun _ hz => (hO _ hz).2
  rw [hX,hY',hO',hL,sum_empty,add_zero] at hr
  have hne : α ≠ β := fun h' => hf.2 (h.phase_injective _ _ h')
  have h₀ := arc_triangle_bound (unitAngle_norm _) (unitAngle_norm _)
    (show ‖t‖ = 1 by unfold t α β; rw [norm_div,norm_mul,unitAngle_norm,unitAngle_norm,
      one_mul,div_one]) hne ht ht' h.ready.2.2.2.2.1 hr
  exact (not_lt.mpr h₀) hnum

end ArcWindow
end Orchard

#print axioms Orchard.ArcEdge.exhaust
#print axioms Orchard.ArcWindow.edge_exceptional
