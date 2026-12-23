import research.translation.CanonicalSemantics
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift scale_scale)
variable {S : Finset Point} {H K : Finset Homogeneous}

section Tangents
variable {C E : Curve}

/-- An affine equation up to scalar determines the projective residual
on the tangent as well, including a possible residual at infinity. -/
theorem tangent_same (h : RealRows.Proportional C.F E.F)
    (p : Pt C) (q : Pt E) (e : p.rep = q.rep) :
    (star p p).rep = (star q q).rep := by
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨u,v,f⟩ := homogeneous_pencil (F := E.F) (G := E.F) (H := C.F)
    ⟨a,0,fun x y => by rw [ha,zero_mul,add_zero]⟩
  let c := u+v
  have eq (P) : value C.F P = c*value E.F P := by rw [f]; unfold c; ring
  have d (P Q) : D C.F P Q = c * D E.F P Q := by
    have r := eq (comb P Q 1 1)
    have s := eq (comb P Q 1 (-1))
    rw [value_comb,value_comb] at r s
    linear_combination (r-s)/2 - eq Q
  have nc : c ≠ 0 := by
    obtain ⟨Q,hQ⟩ := p.smooth
    exact left_ne_zero_of_mul ((d _ _).symm.trans_ne hQ)
  obtain ⟨Q,i,t⟩ := tangent_direction p.zero p.normal.valid p.smooth
  obtain ⟨b,nb,hb⟩ := star_tangent i t
  rw [e] at i hb
  rw [d,e] at t
  obtain ⟨k,_,hk⟩ := star_tangent (p := q) i ((mul_eq_zero.mp t).resolve_left nc)
  have r : residual C.F q.rep Q = (residual E.F q.rep Q).scale c := by
    rw [ProjectiveCubic.residual,ProjectiveCubic.residual,eq,d]
    apply Homogeneous.ext <;> simp only [comb,Homogeneous.scale] <;> ring
  apply normal_unique (a := k/(b*c)) (Pt.normal _) (Pt.normal _)
  rw [hb,hk,r,scale_scale,scale_scale,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero nb nc)]

theorem completion_same (h : RealRows.Proportional C.F E.F) {x y : Point}
    (hx : x ∈ smoothSet S C.F) (hy : y ∈ smoothSet S C.F) (o : Pt C) (e : Pt E) :
    (star (label o x) (label o y)).rep = (star (label e x) (label e y)).rep := by
  by_cases n : x = y
  · subst y
    have hx' : x ∈ smoothSet S E.F := h.smoothSet_eq S ▸ hx
    exact tangent_same h _ _ ((label_rep o hx).trans (label_rep e hx').symm)
  exact Second.secant_same h hx hy n o e

theorem majority_completion {B A : Finset (Pt C)} (cl : ∀ x ∈ B, ∀ y ∈ B, star x y ∈ B)
    (sub : A ⊆ B) (big : B.card < 2*A.card) (z : Pt C) (hz : z ∈ B) :
    ∃ x ∈ A, ∃ y ∈ A, star x y = z := by
  have l := card_sdiff_add_card_eq_card sub
  have lt : ((B \ A).image (star z)).card < A.card := card_image_le.trans_lt (by omega)
  obtain ⟨x,hx,k⟩ := exists_mem_notMem_of_card_lt_card lt
  have hy : star x z ∈ A := by
    by_contra n
    exact k (mem_image.mpr ⟨star x z,mem_sdiff.mpr ⟨cl x (sub hx) z hz,n⟩,
      by rw [star_comm x z,star_star]⟩)
  exact ⟨x,hx,star x z,hy,star_star _ _⟩
end Tangents

/-- Only shared affine observations are required. -/
theorem majority_subset (p : Parent H) (q : Parent K) (X : Finset Point)
    (h : X.image lift ⊆ H) (k : X.image lift ⊆ K) (n : 10 ≤ X.card)
    (big : H.card < 2*X.card) : H ⊆ K := by
  obtain ⟨C,B,_,cl,rfl⟩ := (parent_iff _).mp p
  obtain ⟨E,T,_,ct,rfl⟩ := (parent_iff _).mp q
  have aux {F : Curve} (U : Finset (Pt F)) (s : X.image lift ⊆ U.image Pt.rep) :
      X ⊆ smoothSet X F.F ∧ ∀ o : Pt F, X.image (label o) ⊆ U := by
    have sub : X ⊆ smoothSet X F.F := fun x hx =>
      retained_smooth X U (mem_filter.mpr ⟨hx,s (mem_image_of_mem _ hx)⟩)
    refine ⟨sub,?_⟩
    intro o r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,ey⟩ := mem_image.mp (s (mem_image_of_mem _ hx))
    exact Pt.ext (ey.trans (label_rep o (sub hx)).symm) ▸ hy
  obtain ⟨sx,ax⟩ := aux B h
  obtain ⟨sy,ay⟩ := aux T k
  have f := proportional_of_subset C.full C.noLine E.full
    (S := X) (n.trans (card_le_card sx)) ((smoothSet_subset X C.F).trans sy)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < X.card by omega)
  let o := affinePoint C t (mem_smoothSet.mp (sx ht)).2.1 (mem_smoothSet.mp (sx ht)).2.2
  let e := affinePoint E t (mem_smoothSet.mp (sy ht)).2.1 (mem_smoothSet.mp (sy ht)).2.2
  rw [card_image_of_injective _ (show Function.Injective (@Pt.rep C) from fun _ _ he => Pt.ext he)] at big
  have ma : (X.image (label o)).card = X.card :=
    card_image_of_injOn ((label_inj o X).mono (show (X : Set Point) ⊆ smoothSet X C.F from sx))
  intro P hP
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
  obtain ⟨u,hu,v,hv,rfl⟩ := majority_completion cl (ax o) (by omega) z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,ct _ (ay e (mem_image_of_mem _ hx)) _ (ay e (mem_image_of_mem _ hy)),
    (completion_same f (sx hx) (sx hy) o e).symm⟩

end Orchard.RealRows.TheoremC
