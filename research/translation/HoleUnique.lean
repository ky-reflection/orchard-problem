import Orchard.RestoreUpper
import Orchard.RealRows

/-! A sparse deletion can be reconstructed from the residual intersections
of secants through the surviving points. The coordinates are normalized
so that even missing points at infinity can be compared across equations. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic Homogeneous

variable {C E : Curve} {S : Finset Point} {o : Pt C} {e : Pt E}

theorem secant_same (h : RealRows.Proportional C.F E.F) {x y : Point}
    (hx : x ∈ smoothSet S C.F) (hy : y ∈ smoothSet S C.F) (hne : x ≠ y)
    (o : Pt C) (e : Pt E) :
    (star (label o x) (label o y)).rep = (star (label e x) (label e y)).rep := by
  have hx' : x ∈ smoothSet S E.F := h.smoothSet_eq S ▸ hx
  have hy' : y ∈ smoothSet S E.F := h.smoothSet_eq S ▸ hy
  obtain ⟨a,ha,h₁⟩ := star_secant (show label o x ≠ label o y from
    fun he => hne (label_inj o S hx hy he))
  obtain ⟨b,hb,h₂⟩ := star_secant (show label e x ≠ label e y from
    fun he => hne (label_inj e S hx' hy' he))
  rw [label_rep o hx,label_rep o hy] at h₁
  rw [label_rep e hx',label_rep e hy'] at h₂
  obtain ⟨c,hc,hfg⟩ := h
  have hd (p q : Point) : D C.F (lift p) (lift q) = c * D E.F (lift p) (lift q) := by
    rw [D_lift,D_lift,hfg]
    unfold direction
    rw [dx_scale hfg,dy_scale hfg]
    ring
  have hs : ProjectiveCubic.secant C.F (lift x) (lift y) = (ProjectiveCubic.secant E.F (lift x) (lift y)).scale c := by
    unfold ProjectiveCubic.secant
    rw [hd,hd]
    dsimp only [comb,scale]
    congr 1 <;> ring
  apply normal_unique (a := b/(a*c)) (Pt.normal _) (Pt.normal _)
  rw [h₁,h₂,hs,scale_scale,scale_scale,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero ha hc)]

variable {A B : Finset (Pt C)}

theorem recover (o : Pt C)
    (hc : letI := asGroup o (medial C); CompletionClosed (star o o) B)
    (hs : A ⊆ B) (hn : (B \ A).card + 4 < A.card) {z : Pt C} (hz : z ∈ B) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ star x y = z := by
  let _ := asGroup o (medial C)
  let bad := A.filter fun x => (2:ℕ) • x = star o z
  have hu : ((B \ A).image (star z) ∪ bad).card < A.card := by
    have hb : bad.card ≤ 4 := twice_le_four o (medial C) A _
    exact (card_union_le _ _).trans_lt ((Nat.add_le_add card_image_le hb).trans_lt hn)
  obtain ⟨x,hx,hnx⟩ := exists_mem_notMem_of_card_lt_card hu
  have hy : star x z ∈ A := by
    by_contra ha
    have hb := hc x (hs hx) z hz
    rw [completion o (medial C)] at hb
    exact hnx (mem_union_left _ (mem_image.mpr ⟨star x z,mem_sdiff.mpr ⟨hb,ha⟩,
      by rw [star_comm x z,star_star]⟩))
  refine ⟨x,hx,star x z,hy,?_,star_star x z⟩
  intro he
  have he' : star x x = z := by
    calc
      star x x = star x (star x z) := congrArg (star x) he
      _ = z := star_star _ _
  apply hnx
  apply mem_union_right
  exact mem_filter.mpr ⟨hx,(twice_iff o (medial C) x (star o z)).mpr (by rw [star_star,he'])⟩

def Parent (S : Finset Point) (o : Pt C) (B : Finset (Pt C)) : Prop :=
  letI := asGroup o (medial C)
  smoothSet S C.F = S ∧ CompletionClosed (star o o) B ∧
  S.image (label o) ⊆ B ∧ (B \ S.image (label o)).card + 4 < S.card

variable {T : Finset (Pt E)}

theorem Parent.subset (h : Parent S o B) (g : Parent S e T) (hn : 10 ≤ S.card) :
    B.image Pt.rep ⊆ T.image Pt.rep := by
  obtain ⟨hw,hc,hs,hb⟩ := h
  obtain ⟨hw',hc',hs',_⟩ := g
  have prop := proportional_of_subset C.full C.noLine E.full
    (S := S) (by rwa [hw]) (by rw [hw,hw'])
  have ha : (S.image (label o)).card = S.card :=
    card_image_of_injOn (by rw [← hw]; exact label_inj o S)
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := recover o hc hs (by rwa [ha]) hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have hEq := secant_same prop (S := S) (by rwa [hw] : a ∈ smoothSet S C.F)
    (by rwa [hw] : b ∈ smoothSet S C.F) (fun he => hne (congrArg _ he)) o e
  let _ := asGroup e (medial E)
  have hm := hc' _ (hs' (mem_image_of_mem _ ha)) _ (hs' (mem_image_of_mem _ hb))
  rw [completion e (medial E)] at hm
  exact mem_image.mpr ⟨_,hm,hEq.symm⟩

theorem Parent.holes (h : Parent S o B) :
    (B \ S.image (label o)).image Pt.rep = B.image Pt.rep \ S.image lift := by
  have he : (S.image (label o)).image Pt.rep = S.image lift := by
    rw [image_image]
    exact image_congr (fun x hx => label_rep o (by rwa [h.1] : x ∈ smoothSet S C.F))
  rw [← he,image_sdiff_of_injOn (fun _ _ _ _ he => Pt.ext he) h.2.2.1]

theorem parent_unique (h : Parent S o B) (g : Parent S e T) (hn : 10 ≤ S.card) :
    RealRows.Proportional C.F E.F ∧ B.image Pt.rep = T.image Pt.rep ∧
    (B \ S.image (label o)).image Pt.rep = (T \ S.image (label e)).image Pt.rep := by
  have he := Subset.antisymm (h.subset g hn) (g.subset h hn)
  exact ⟨proportional_of_subset C.full C.noLine E.full
    (S := S) (by rwa [h.1]) (by rw [h.1,g.1]),he,by rw [h.holes,g.holes,he]⟩

#print axioms parent_unique

end Orchard.RealRows.Second
