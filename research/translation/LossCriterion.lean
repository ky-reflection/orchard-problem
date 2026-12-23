import research.translation.QuantizationBound
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

/-- Inserting outsiders can create a triple through an old ordinary
line or through a second outsider. Work with actual distinct lines. -/
theorem gained_bound (sub : A ⊆ S)
    (cap : ∀ p ∈ S \ A, (incidentLines A p 2).card ≤ k) :
    gained S A ≤ (S \ A).card * (k + (S \ A).card) := by
  let f := fun p => incidentLines S p 3
  have s : tripleLines S \ tripleLines A ⊆ (S \ A).biUnion f := by
    intro l hl
    obtain ⟨a,b⟩ := mem_sdiff.mp hl
    obtain ⟨line,count⟩ := mem_tripleLines.mp a
    have n : ¬ pointsOn S l ⊆ pointsOn A l := fun h => b (mem_tripleLines.mpr
      ⟨line,by rw [Subset.antisymm h (filter_subset_filter _ sub)] at count; exact count⟩)
    obtain ⟨p,hp,np⟩ := not_subset.mp n
    obtain ⟨hs,e⟩ := mem_pointsOn.mp hp
    exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hs,fun ha => np (mem_pointsOn.mpr ⟨ha,e⟩)⟩,
      (mem_incidentLines (by decide)).mpr ⟨⟨line,count⟩,e⟩⟩
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro p hp
  have a := mem_sdiff.mp hp
  let X := (S \ A).erase p
  have h : A ∪ X = S.erase p := by
    ext x
    simp only [X,mem_union,mem_erase,mem_sdiff]
    grind
  have d : Disjoint X A := disjoint_left.mpr fun x hx => (mem_sdiff.mp (mem_erase.mp hx).2).2
  have b := (incident_union_bounds d (notMem_erase p (S \ A)) (by decide : 2 ≤ 2)).1
  rw [h,incidentLines_erase a.1 (by decide : 2 ≤ 2)] at b
  exact b.trans (Nat.add_le_add (cap _ hp) (card_le_card (erase_subset _ _)))

theorem gained_real (S : Finset Point) (p : Parent H) :
    gained S (retained S H) ≤ outside S H * (6+holes S H+outside S H) := by
  obtain ⟨C,o,B,_,cl,rfl⟩ := p
  let _ := asGroup o (medial C)
  let W := smoothSet S C.F
  let A := retained S (B.image Pt.rep)
  have eq : A = Orchard.retained W (label o) B := by
    ext x
    constructor
    · intro h
      have s := retained_smooth S B h
      obtain ⟨y,hy,he⟩ := mem_image.mp (mem_filter.mp h).2
      exact mem_filter.mpr ⟨s,Pt.ext (he.trans (label_rep o s).symm) ▸ hy⟩
    intro h
    obtain ⟨s,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_smoothSet.mp s).1,mem_image.mpr ⟨_,k,label_rep o s⟩⟩
  have e : (S \ A).card = outside S (B.image Pt.rep) := by
    have := card_sdiff_add_card_eq_card (retained_subset S (B.image Pt.rep))
    have := outside_count S (B.image Pt.rep)
    unfold A outside
    omega
  rw [← e]
  apply gained_bound (retained_subset _ _)
  intro p hp
  have hm := group_model o (medial C) S
  have k := mem_sdiff.mp hp
  change p ∈ S ∧ p ∉ A at k
  change (incidentLines A p 2).card ≤ _
  rw [eq]
  by_cases hw : p ∈ W
  · rw [hm.outlier_lines cl (mem_sdiff.mpr ⟨hw,eq ▸ k.2⟩),card_empty]
    exact Nat.zero_le _
  have b := hm.exterior_lines cl (exterior_control o (medial C) S) (mem_sdiff.mpr ⟨k.1,hw⟩)
  rw [hole_count] at b
  exact b

def destruction (S : Finset Point) (H : Finset Homogeneous) :=
  lost S (retained S H)

/-- The entire leading projected error is the number of destroyed lines.
There is no concurrency hypothesis here. -/
theorem destruction_bound (S : Finset Point) (p : Parent H) :
    2*defects S ≤ (cost S H+2)*S.card + 6*destruction S H ∧
    (cost S H+2)*S.card + 6*destruction S H ≤ 2*defects S+50*(cost S H+1)^2 := by
  constructor
  · obtain ⟨C,o,B,_,cl,rfl⟩ := p
    have e := retained_identity S o B cl
    dsimp only at e
    unfold destruction
    rw [e]
    omega
  let A := retained S H
  have a : A.image lift ⊆ H := by unfold A; rw [retained_image]; exact inter_subset_right
  have d : cost A H = holes S H := by
    rw [cost,outside,sdiff_eq_empty_iff_subset.mpr a,card_empty,mul_zero,add_zero,
      holes,holes]
    unfold A
    rw [retained_image,sdiff_inter_self_right]
  have k := gain_side A p
  rw [d] at k
  have n : A.card + outside S H = S.card := (Nat.add_comm _ _).trans (outside_count S H)
  have t := pair_balance S
  rw [← n] at t ⊢
  unfold destruction cost
  have g := gained_real S p
  nlinarith only [k,t,pair_balance A,balance S A,g,Nat.zero_le (holes S H),
    Nat.zero_le (outside S H),Nat.zero_le (holes S H * outside S H),
    sq_nonneg (holes S H : ℤ),sq_nonneg (outside S H : ℤ)]

end Spectrum

end Orchard.RealRows.TheoremC
