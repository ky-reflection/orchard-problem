import research.translation.ProjectiveRays
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

def external (S : Finset Point) (H : Finset Homogeneous) := S \ retained S H
def incidence (H : Finset Homogeneous) (E : Finset Point) := ∑ p ∈ E, (rays H p).card

theorem ext_card (S : Finset Point) (H : Finset Homogeneous) :
    (external S H).card = outside S H := by
  have := card_sdiff_add_card_eq_card (retained_subset S H)
  have := outside_count S H
  unfold external outside
  omega

theorem ext_not (h : p ∈ external S H) : lift p ∉ H := by
  obtain ⟨s,n⟩ := mem_sdiff.mp h
  exact fun a => n (mem_filter.mpr ⟨s,a⟩)

theorem deletion (par : Parent H) (hp : p ∈ external S H) :
    incidentLines (retained S H) p 3 ⊆ rays H p ∧
    (rays H p).card ≤ (incidentLines (retained S H) p 3).card + holes S H := by
  rw [← affine_rays (mem_sdiff.mp hp).2,retained_image]
  have sub (l : Set Point) : sites (S.image lift ∩ H) p l ⊆ sites H p l :=
    filter_subset_filter _ inter_subset_right
  constructor
  · intro l hl
    exact ray_iff.mpr (le_antisymm (site_cap par (ext_not hp) l)
      ((ray_iff.mp hl).symm.le.trans (card_le_card (sub l))))
  have cover : rays H p ⊆ rays (S.image lift ∩ H) p ∪ (H \ S.image lift).image (chord p) := by
    intro l hl
    apply mem_union.mpr
    by_cases allMem : sites H p l ⊆ sites (S.image lift ∩ H) p l
    · exact Or.inl (ray_iff.mpr (by rw [Subset.antisymm (sub l) allMem,ray_iff.mp hl]))
    obtain ⟨x,hx,n⟩ := not_subset.mp allMem
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact Or.inr (mem_image.mpr ⟨_,mem_sdiff.mpr
      ⟨m,fun a => n (mem_filter.mpr ⟨mem_inter.mpr ⟨a,m⟩,e⟩)⟩,e⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem loss_union (sub : A ⊆ S) :
    tripleLines A \ tripleLines S = (S \ A).biUnion fun p => incidentLines A p 3 := by
  ext l
  constructor
  · intro hl
    obtain ⟨a,b⟩ := mem_sdiff.mp hl
    obtain ⟨line,count⟩ := mem_tripleLines.mp a
    have n : ¬ pointsOn S l ⊆ pointsOn A l := fun h => b (mem_tripleLines.mpr
      ⟨line,by rw [Subset.antisymm h (filter_subset_filter _ sub),count]⟩)
    obtain ⟨p,hp,np⟩ := not_subset.mp n
    obtain ⟨hs,e⟩ := mem_pointsOn.mp hp
    exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hs,fun ha => np (mem_pointsOn.mpr ⟨ha,e⟩)⟩,
      (mem_incidentLines (by decide)).mpr ⟨⟨line,count⟩,e⟩⟩
  intro hl
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hl
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  obtain ⟨t,m⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp h
  refine mem_sdiff.mpr ⟨mem_tripleLines.mpr t, fun u => ?_⟩
  have eq := eq_of_subset_of_card_le (show pointsOn A l ⊆ pointsOn S l from
    filter_subset_filter _ sub) ((mem_tripleLines.mp u).2.trans t.2.symm).le
  exact b (mem_pointsOn.mp (eq.symm ▸ (mem_pointsOn.mpr ⟨a,m⟩ : p ∈ pointsOn S l))).1

theorem overlap (A E : Finset Point) :
    ∑ p ∈ E, (incidentLines A p 3).card ≤
      (E.biUnion fun p => incidentLines A p 3).card + E.card.choose 2 := by
  let f := fun p => incidentLines A p 3
  induction E using Finset.induction_on with
  | empty => simp
  | @insert p E hp ih =>
    have sub : f p ∩ E.biUnion f ⊆ E.image (line p) := by
      intro l hl
      obtain ⟨a,b⟩ := mem_inter.mp hl
      obtain ⟨q,hq,m⟩ := mem_biUnion.mp b
      have k := (mem_incidentLines (by decide : 2 ≤ 3)).mp a
      exact mem_image.mpr ⟨_,hq,(line_unique k.1.1 k.2
        ((mem_incidentLines (by decide : 2 ≤ 3)).mp m).2 (by grind)).symm⟩
    have b := (card_le_card sub).trans card_image_le
    have e := card_union_add_card_inter (f p) (E.biUnion f)
    rw [sum_insert hp,biUnion_insert,card_insert_of_notMem hp,Nat.choose_succ_succ,Nat.choose_one_right]
    change (incidentLines A p 3).card + _ ≤ _ + (E.card + E.card.choose 2)
    unfold f at *
    omega

theorem incidence_loss (S : Finset Point) (par : Parent H) :
    destruction S H ≤ incidence H (external S H) ∧
    incidence H (external S H) ≤ destruction S H +
      outside S H * holes S H + (outside S H).choose 2 := by
  rw [destruction,lost,loss_union (retained_subset S H),← ext_card]
  let E := external S H
  let A := retained S H
  constructor
  · exact card_biUnion_le.trans (sum_le_sum fun p hp => card_le_card (deletion par hp).1)
  have e := sum_le_sum (s := E) (fun p hp => (deletion par hp).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at e
  apply e.trans
  have u := overlap A E
  change (∑ p ∈ E, (incidentLines A p 3).card) + E.card * holes S H ≤
    (E.biUnion fun p => incidentLines A p 3).card + E.card * holes S H + E.card.choose 2
  omega

end Spectrum
end Orchard.RealRows.TheoremC
