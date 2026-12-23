import research.translation.IncidenceLimit
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

theorem clip (par : Parent H) (big : 111000 ≤ H.card)
    (off : ∀ p ∈ E, lift p ∉ H) :
    ∃ F ⊆ E, 48*incidence H F ≤ 2*H.card ∧
      (incidence H E = incidence H F ∨ H.card ≤ 48*incidence H F) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp [incidence],Or.inl rfl⟩
  | @insert p E hp ih =>
    obtain ⟨F,sub,u,v⟩ := ih fun x hx => off x (mem_insert_of_mem hx)
    by_cases h : H.card ≤ 48*incidence H F
    · exact ⟨F,sub.trans (subset_insert _ _),u,Or.inr h⟩
    have b := pencil_count par (off p (mem_insert_self _ _)) (show 2 ≤ 48 by decide)
    refine ⟨insert p E,Subset.rfl,?_,Or.inl rfl⟩
    have e := v.resolve_right h
    unfold incidence at *
    rw [sum_insert hp,e]
    omega

def visible (H : Finset Homogeneous) :=
  (H.filter fun X => X.z = 1).image fun X => ((X.x,X.y) : Point)

theorem visible_iff : p ∈ visible H ↔ lift p ∈ H := by
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    have z := mem_filter.mp hX
    have e : lift (X.x,X.y) = X := Homogeneous.ext rfl rfl z.2.symm
    rw [e]; exact z.1
  exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem infinity_count (par : Parent H) : holes (visible H) H ≤ 3 := by
  obtain ⟨C,o,B,_,_,rfl⟩ := par
  let U := B.filter fun x => x.rep.z ≠ 1
  have sub : B.image Pt.rep \ (visible (B.image Pt.rep)).image lift ⊆ U.image Pt.rep := by
    intro X h
    obtain ⟨h,m⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,fun z => m ?_⟩,rfl⟩
    exact mem_image.mpr ⟨_,visible_iff.mpr (by rw [lift_affineCoords z]; exact mem_image_of_mem _ hx),
      lift_affineCoords z⟩
  apply ((card_le_card sub).trans card_image_le).trans
  by_contra! h
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have u : U ⊆ {x,y,star x y} := by
    intro z hz
    by_cases a : x = z
    · simp [a]
    by_cases b : y = z
    · simp [b]
    have inf (r : Pt C) (hr : r ∈ U) := at_infinity (mem_filter.mp hr).2
    have e := (star_collinear n a b).mpr (by simp [det,inf x hx,inf y hy,inf z hz])
    simp [e]
  have k := (card_le_card u).trans (card_insert_le _ _)
  have v := card_insert_le y ({star x y} : Finset _)
  rw [card_singleton] at v
  omega

/-- A finite subproblem whose normalized incidence is inside the first
rounding interval. Every visible parent site is used. -/
theorem sample (par : Parent H) (big : 111000 ≤ H.card) (sm : 4*E.card ≤ H.card)
    (off : ∀ p ∈ E, lift p ∉ H) :
    ∃ S : Finset Point, 3*H.card ≤ 4*S.card ∧ S.card ≤ 2*H.card ∧
      edits S H ≤ E.card+3 ∧ model S = H ∧ 24*mass S ≤ H.card ∧
      (incidence H E = mass S ∨ H.card ≤ 48*mass S) := by
  obtain ⟨F,sub,u,v⟩ := clip par big off
  let T := visible H ∪ F
  have ext : external T H = F := by
    ext x
    simp only [external,T,retained,mem_sdiff,mem_filter,mem_union,visible_iff]
    have : x ∈ F → lift x ∉ H := fun h => off _ (sub h)
    tauto
  have b : holes T H ≤ 3 := by
    apply le_trans _ (infinity_count par)
    exact card_le_card (sdiff_subset_sdiff Subset.rfl (image_mono lift subset_union_left))
  have e := ext_card T H
  rw [ext] at e
  have d : edits T H = outside T H + holes T H := edits_eq _ _
  have k := counts T H
  have f := card_le_card sub
  have m := model_eq (S := T) (by omega) (H := H) ⟨par,by omega⟩
  refine ⟨T,by omega,by omega,by omega,m,?_⟩
  rw [mass,m,ext]
  exact ⟨by omega,v⟩

end Spectrum
end Orchard.RealRows.TheoremC
