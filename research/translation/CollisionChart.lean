import research.translation.CollisionKernel
import research.translation.BandModels
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

section Transport
variable {G K : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup K] [DecidableEq K]

theorem transport {κ : K} {g : G → K} (i : Function.Injective g)
    (h : ∀ x y, g (0-(x+y)) = κ - (g x+g y)) (U X : Finset G) :
    correction κ (U.image g) (X.image g) = correction 0 U X := by
  have tang : tangentPoints κ (X.image g) = (tangentPoints 0 X).image g := by
    ext y
    constructor
    · intro m
      obtain ⟨a,b⟩ := mem_filter.mp m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      rw [← h,i.mem_finset_image] at b
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,b⟩)
    intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    apply mem_filter.mpr
    rw [← h,i.mem_finset_image,i.mem_finset_image]
    exact mem_filter.mp hx
  have fl : flexes κ (X.image g) = (flexes 0 X).image g := by
    ext y
    constructor
    · intro m
      obtain ⟨a,b⟩ := mem_flexes.mp m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem _ (mem_flexes.mpr ⟨hx,i ((h x x).trans b)⟩)
    intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_flexes.mp hx
    exact mem_flexes.mpr ⟨mem_image_of_mem _ a,(h x x).symm.trans (congrArg g b)⟩
  rw [correction,tang,fl,← image_sdiff _ _ i,← image_sdiff _ _ i,
    card_missingPairs_image g i h,card_image_of_injective _ i,card_image_of_injective _ i]
  rfl

end Transport

open Lemniscate
open scoped Lemniscate
variable {M : ℕ} [NeZero M]

/-- All retained labels must be affine in the same fixed chart of the
lemniscate. Only the parent is allowed to include a point at infinity. -/
def Placed (R : Finset (ZMod M)) (S : Finset Point) :=
  ∃ g : ZMod M → Pt curve, Function.Injective g ∧
    (∀ x y, star (g x) (g y) = g (-(x+y))) ∧
    (∀ x ∈ univ \ R, (g x).rep.z = 1) ∧
    S.image lift = ((univ \ R).image g).image Pt.rep ∧
    model S = (univ.image g).image Pt.rep

theorem realize {R : Finset (ZMod M)} {n r q t f : ℕ}
    (h : Counts R r q t f) (a : n+r=M) (large : 27 ≤ n) (near : 3*r<n)
    (g : ZMod M → Pt curve) (i : Function.Injective g)
    (st : ∀ x y, star (g x) (g y) = g (-(x+y)))
    (fin : ∀ x ∈ univ \ R, (g x).rep.z = 1) :
    ∃ S, Placed R S ∧ S.card = n ∧ weight S = r ∧
      2*defects S + (q+3*t+2*f) = (r+2)*n := by
  let B := univ.image g
  let H := B.image Pt.rep
  let X := univ \ R
  let S := X.image (Nested.plain ∘ g)
  have eq (x) (hx : x ∈ X) : lift (Nested.plain (g x)) = (g x).rep :=
    Homogeneous.ext rfl rfl (fin x hx).symm
  have im : S.image lift = (X.image g).image Pt.rep := by
    unfold S
    rw [image_image,image_image]
    exact image_congr eq
  have sub : S.image lift ⊆ H := im ▸ image_mono _ (image_mono _ (subset_univ _))
  have lab : S.image (label O) = X.image g := by
    apply image_injective (show Function.Injective (@Pt.rep curve) from fun _ _ e => Pt.ext e)
    rw [← im,image_image]
    exact image_congr fun x hx => label_rep O (retained_smooth S B (mem_filter.mpr ⟨hx,sub (mem_image_of_mem _ hx)⟩))
  have size : S.card = n := by
    rw [← Nested.lift_card,im,card_image_of_injective _ (show Function.Injective (@Pt.rep curve)
      from fun _ _ e => Pt.ext e),card_image_of_injective _ i]
    have c := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ,ZMod.card,h.size] at c
    unfold X
    omega
  have step (x y) : g (0-(x+y)) = star O O - (g x+g y) := by
    rw [zero_sub,← st,completion O (medial curve)]
  have cl : CompletionClosed (star O O) B := by
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    rw [← step]
    exact mem_image_of_mem _ (mem_univ _)
  have p : Parent H := ⟨curve,O,B,univ_nonempty.image _,cl,rfl⟩
  have u : outside S H = 0 := by rw [outside,sdiff_eq_empty_iff_subset.mpr sub,card_empty]
  have v : holes S H = r := by
    have y := counts S H
    rw [u,size] at y
    unfold H B at y
    rw [card_image_of_injective _ (show Function.Injective (@Pt.rep curve) from fun _ _ e => Pt.ext e),
      card_image_of_injective _ i,card_univ,ZMod.card] at y
    unfold H B
    omega
  have c : cost S H = r := by rw [cost,u,v]; omega
  have d : decodes S H := by
    refine ⟨p,?_⟩
    rw [edits_eq,size]; unfold holes at v; unfold outside at u; omega
  have l : 27 ≤ S.card := size.symm ▸ large
  refine ⟨S,⟨g,i,st,fin,im,model_eq l d⟩,size,(read_model l d).trans c,?_⟩
  have e := retained_identity S O B cl
  have re : retained S H = S := Subset.antisymm (retained_subset _ _)
    (fun _ m => mem_filter.mpr ⟨m,sub (mem_image_of_mem _ m)⟩)
  dsimp only at e
  rw [re,u,c,size,lab,transport i step] at e
  have z : (univ : Finset (ZMod M)) \ X = R := Finset.sdiff_sdiff_eq_self (subset_univ R)
  unfold correction at e
  rw [z,h.missing,h.tangents,h.flex,lost,gained,zero_mul] at e
  omega

end Spectrum.Collision
end Orchard.RealRows.TheoremC
