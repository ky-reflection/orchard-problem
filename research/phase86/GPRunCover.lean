import research.phase86.GPRunLoss
import research.phase86.GPArcDyadic
import research.translation.Phase7Filter

/-! All valid traced runs in the original arrangement may be used at once.
    We do not assume the supplied run lists are disjoint or duplicate-free. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

def OnTrace (S : Finset Point) (F : Finset (Finset Point)) (u : ℕ) (z : Point) (d : Run) :=
  d.Valid S z ∧ d.Traced S z ∧ 2*u ≤ d.m ∧ ∃ X ∈ F, d.partners ⊆ X

def Covered (S : Finset Point) (F : Finset (Finset Point)) (u : ℕ) (z x : Point) : Prop :=
  ∃ d : Run, d.Valid S z ∧ d.Traced S z ∧ 2*u ≤ d.m ∧ x ∈ d.partners ∧
    ∃ X ∈ F, d.partners ⊆ X

def row (S : Finset Point) (F : Finset (Finset Point)) (u : ℕ) (z : Point) :=
  S.filter (Covered S F u z)

def allSupports (S : Finset Point) := S.powerset.filter (Support S)

theorem mem_all {S X : Finset Point} : X ∈ allSupports S ↔ Support S X :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

def alongRun (S : Finset Point) (z x y : Point) : Prop :=
  x ≠ y ∧ ∃ r t, Regular S z x r ∧ Regular S z y t ∧
    Dual.IsBase S z x t ∧ Dual.IsBase S z y r

variable {S : Finset Point} {F : Finset (Finset Point)} {u : ℕ} {z x y : Point}

theorem along_symm (h : alongRun S z x y) : alongRun S z y x := by
  obtain ⟨hne,r,t,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hne.symm,t,r,h₂,h₁,h₄,h₃⟩

theorem along_degree (hs : Dual.Spans S) {a b c : Point}
    (ha : alongRun S z x a) (hb : alongRun S z x b) (hc : alongRun S z x c) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨_,r,s,hr,h₁,b₁,_⟩ := ha
  obtain ⟨_,_,t,_,h₂,b₂,_⟩ := hb
  obtain ⟨_,_,v,_,h₃,b₃,_⟩ := hc
  by_cases h : s = t
  · subst t
    exact .inl (h₁.swap_last.unique h₂.swap_last)
  rcases Dual.IsBase.pair hs hr b₁ b₂ h b₃ with e|e
  · subst v
    exact .inr (.inl (h₁.swap_last.unique h₃.swap_last))
  · subst v
    exact .inr (.inr (h₂.swap_last.unique h₃.swap_last))

theorem traced_path {d : Run} (h : d.Valid S z) (ht : d.Traced S z) :
    SimplePath (alongRun S z) d.m d.q where
  step i hi := ⟨h.q_ne (by omega) hi (by omega),d.r i,d.r (i+1),
    h.central _ (by omega),h.central _ hi,(ht _ hi).2,(ht _ hi).1⟩
  inj _ _ hi hj he := h.q_ne hi hj he

def firsts (d : Run) := (range d.m).image d.q

theorem Covered.first (h : Covered S F u z x) :
    ∃ d, OnTrace S F u z d ∧ x ∈ firsts d := by
  obtain ⟨d,hv,ht,hl,hx,X,hX,sub⟩ := h
  rcases Run.partners_cases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨d,⟨hv,ht,hl,X,hX,sub⟩,mem_image_of_mem _ (mem_range.mpr hi)⟩
  · exact ⟨d.flip,⟨hv.flip,ht.flip,hl,X,hX,by rwa [Run.partners_flip]⟩,
      mem_image_of_mem _ (mem_range.mpr hi)⟩

theorem row_cover (hs : Dual.Spans S) (F : Finset (Finset Point)) (u : ℕ) (z : Point) :
    ∃ W : Finset Run, (∀ d ∈ W, OnTrace S F u z d) ∧
      row S F u z ⊆ W.biUnion firsts ∧
      ∀ p, (W.filter fun d => p ∈ firsts d).card ≤ 2 := by
  let R := row S F u z
  have rep (p : Point) (hp : p ∈ R) := Covered.first (mem_filter.mp hp).2
  let _ : Nonempty Run := ⟨⟨0,fun _ => z,fun _ => z,z,z⟩⟩
  choose! f hf hmem using rep
  let D := R.image f
  have valid (d : Run) (hd : d ∈ D) : OnTrace S F u z d := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact hf p hp
  obtain ⟨W,sub,eq,hW⟩ := minimal_path_subcover (Adj := alongRun S z)
    (fun _ _ => along_symm) (fun _ _ _ _ => along_degree hs) D Run.m Run.q
    (fun d hd => traced_path (valid d hd).1 (valid d hd).2.1)
  refine ⟨W,fun d hd => valid d (sub hd),?_,?_⟩
  · intro p hp
    have e := Finset.ext_iff.mp eq p
    simp only [mem_biUnion,mem_image] at e
    have mem := hmem p hp
    simp only [firsts,mem_image] at mem
    simp only [mem_biUnion,firsts,mem_image]
    exact e.mpr ⟨f p,mem_image_of_mem f hp,mem⟩
  · intro p
    apply le_trans _ (hW p)
    apply card_le_card
    intro d hd
    simp only [mem_filter,firsts,mem_image] at hd ⊢
    exact hd

#print axioms mem_all
#print axioms along_symm
#print axioms along_degree
#print axioms traced_path
#print axioms Covered.first
#print axioms row_cover

end
end OrchardAudit86.GP.Arc
