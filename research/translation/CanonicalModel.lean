import research.translation.TheoremCTail

/-! Edit counts in normalized projective coordinates. The intersection
is formed before labelling, so a singular or exterior original can never
enter the coset via the default value of label. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)

variable {S A : Finset Point} {H H' : Finset Homogeneous} {b : ℕ}

def edits (S : Finset Point) (H : Finset Homogeneous) :=
  ((S.image lift \ H) ∪ (H \ S.image lift)).card

def retained (S : Finset Point) (H : Finset Homogeneous) :=
  S.filter fun p => lift p ∈ H

theorem edits_eq (S : Finset Point) (H : Finset Homogeneous) :
    edits S H = (S.image lift \ H).card + (H \ S.image lift).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1

theorem retained_subset (S : Finset Point) (H : Finset Homogeneous) :
    retained S H ⊆ S := filter_subset _ _

theorem retained_image (S : Finset Point) (H : Finset Homogeneous) :
    (retained S H).image lift = S.image lift ∩ H := by
  ext x
  simp only [retained,mem_image,mem_filter,mem_inter]
  grind

theorem outside_count (S : Finset Point) (H : Finset Homogeneous) :
    (S.image lift \ H).card + (retained S H).card = S.card := by
  have inj : Function.Injective lift :=
    fun _ _ e => Prod.ext (congrArg Homogeneous.x e) (congrArg Homogeneous.y e)
  have e := card_sdiff_add_card_inter (S.image lift) H
  rwa [← retained_image,card_image_of_injective _ inj,card_image_of_injective _ inj] at e

section Labels
variable {C : Curve} {B : Finset (Pt C)}

theorem retained_smooth (S : Finset Point) (B : Finset (Pt C)) :
    retained S (B.image Pt.rep) ⊆ smoothSet S C.F := by
  intro p hp
  obtain ⟨s,m⟩ := mem_filter.mp hp
  obtain ⟨x,hx,eq⟩ := mem_image.mp m
  have e := x.zero
  have f := x.smooth
  rw [eq,value_lift] at e
  rw [eq] at f
  exact mem_smoothSet.mpr ⟨s,e,(smooth_lift e).mp f⟩

theorem retained_labels (S : Finset Point) (o : Pt C) (B : Finset (Pt C)) :
    (retained S (B.image Pt.rep)).image (label o) =
      (smoothSet S C.F).image (label o) ∩ B := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have sm := retained_smooth _ _ hp
    refine mem_inter.mpr ⟨mem_image_of_mem _ sm,?_⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp (mem_filter.mp hp).2
    exact Pt.ext (e.trans (label_rep o sm).symm) ▸ hy
  intro hx
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨(mem_smoothSet.mp hp).1,
    mem_image.mpr ⟨_,hb,label_rep o hp⟩⟩,rfl⟩

theorem intersection_count (S : Finset Point) (o : Pt C) (B : Finset (Pt C)) :
    ((smoothSet S C.F).image (label o) ∩ B).card = (retained S (B.image Pt.rep)).card := by
  rw [← retained_labels]
  exact card_image_of_injOn ((label_inj o S).mono
    (show (retained S (B.image Pt.rep) : Set Point) ⊆ smoothSet S C.F from retained_smooth S B))

theorem hole_count (S : Finset Point) (o : Pt C) (B : Finset (Pt C)) :
    (B \ (smoothSet S C.F).image (label o)).card = (B.image Pt.rep \ S.image lift).card := by
  have l := card_sdiff_add_card_inter B ((smoothSet S C.F).image (label o))
  rw [inter_comm,intersection_count] at l
  have k := card_sdiff_add_card_inter (B.image Pt.rep) (S.image lift)
  rw [inter_comm,← retained_image,card_image_of_injective _
      (show Function.Injective lift from fun _ _ e =>
        Prod.ext (congrArg Homogeneous.x e) (congrArg Homogeneous.y e)),
    card_image_of_injective _ (show Function.Injective (@Pt.rep C) from fun _ _ e => Pt.ext e)] at k
  omega

theorem weight_identity (S : Finset Point) (o : Pt C) (B : Finset (Pt C)) :
    let A := (smoothSet S C.F).image (label o)
    (B \ A).card + 2*(S.card - (A ∩ B).card) =
      (B.image Pt.rep \ S.image lift).card + 2*(S.image lift \ B.image Pt.rep).card := by
  dsimp only
  rw [hole_count,intersection_count]
  have := outside_count S (B.image Pt.rep)
  omega
end Labels

theorem model_weight (m : Model S b H) :
    (H \ S.image lift).card + 2*(S.image lift \ H).card + 2 ≤ 2*b := by
  obtain ⟨C,o,B,_,rfl,le⟩ := m
  have w := weight_identity S o B
  dsimp only at le w
  rwa [← w]

/-- Exact bridge for any population and budget. Nonemptiness must be
recorded separately because Model only demands closure and a weight bound. -/
theorem model_nonempty_iff (S : Finset Point) (b : ℕ) (H : Finset Homogeneous) :
    Model S b H ∧ H.Nonempty ↔ Parent H ∧
      (H \ S.image lift).card + 2*(S.image lift \ H).card + 2 ≤ 2*b := by
  constructor
  · rintro ⟨m,n⟩
    refine ⟨?_,model_weight m⟩
    obtain ⟨C,o,B,closed,rfl,_⟩ := m
    exact ⟨C,o,B,image_nonempty.mp n,closed,rfl⟩
  rintro ⟨⟨C,o,B,n,closed,rfl⟩,le⟩
  refine ⟨⟨C,o,B,closed,rfl,?_⟩,n.image _⟩
  have w := weight_identity S o B
  dsimp only at w
  rwa [w]

theorem model_iff (h : b ≤ S.card) :
    Model S b H ↔ Parent H ∧
      (H \ S.image lift).card + 2*(S.image lift \ H).card + 2 ≤ 2*b := by
  rw [← model_nonempty_iff]
  refine ⟨fun m => ⟨m,?_⟩,And.left⟩
  by_contra! empty
  have le := model_weight m
  rw [empty,sdiff_empty] at le
  have k := outside_count S ∅
  simp only [retained,notMem_empty,filter_false,card_empty,sdiff_empty] at k
  omega

theorem parent_model (par : Parent H) (e : edits S H ≤ b) : Model S (b+1) H := by
  rw [edits_eq] at e
  exact ((model_nonempty_iff S (b+1) H).mpr ⟨par,by omega⟩).1

theorem unique_in_ball (h : 10*(b+1)+10 ≤ S.card)
    (p : Parent H) (q : Parent H') (a : edits S H ≤ b) (c : edits S H' ≤ b) : H = H' :=
  (parent_model p a).unique (parent_model q c) h

theorem canonical_size (hn : 60000^3 ≤ S.card) (hr : InRange S) :
    10*(1254*budget S+1)+10 ≤ S.card := by
  have := size hn hr
  have hx : 1 ≤ budget S := le_max_left _ _
  omega

end Orchard.RealRows.TheoremC
