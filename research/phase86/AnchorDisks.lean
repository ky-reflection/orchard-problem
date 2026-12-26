import research.phase86.AnchorStrip

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop}

theorem nearer (x y : ℤ) (n : ℕ) (h : inBox (n+1) (x,y)) :
    (x=0 ∧ y=0) ∨ inBox n (x-1,y) ∨ inBox n (x+1,y) ∨
      inBox n (x,y-1) ∨ inBox n (x,y+1) ∨ inBox n (x-1,y+1) ∨ inBox n (x+1,y-1) := by
  simp only [inBox,inside] at *
  omega

theorem hex_step {u v : Pt} {n : ℕ} (h : v ∈ boxAt u (n+1)) :
    u = v ∨ ∃ (r : Rot) (w : Pt), Slide r u w ∧ v ∈ boxAt w n := by
  rw [mem_boxAt,mem_box] at h
  rcases nearer (v.1-u.1) (v.2-u.2) n h with he|h|h|h|h|h|h
  · exact .inl (Prod.ext (by omega) (by omega))
  all_goals right
  · refine ⟨.zx,(u.1+1,u.2),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inr ?_⟩ <;> simp [first,second,coord] <;> ring
    rw [mem_boxAt,mem_box,show v-(u.1+1,u.2)=(v.1-u.1-1,v.2-u.2) from
      Prod.ext (by simp; ring) rfl]
    exact h
  · refine ⟨.zx,(u.1-1,u.2),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inl ?_⟩ <;> simp [first,second,coord] <;> ring
    rw [mem_boxAt,mem_box,show v-(u.1-1,u.2)=(v.1-u.1+1,v.2-u.2) from
      Prod.ext (by simp; ring) rfl]
    exact h
  · refine ⟨.yz,(u.1,u.2+1),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inl ?_⟩ <;> simp [first,second,coord]
    rw [mem_boxAt,mem_box,show v-(u.1,u.2+1)=(v.1-u.1,v.2-u.2-1) from
      Prod.ext rfl (by simp; ring)]
    exact h
  · refine ⟨.yz,(u.1,u.2-1),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inr ?_⟩ <;> simp [first,second,coord]
    rw [mem_boxAt,mem_box,show v-(u.1,u.2-1)=(v.1-u.1,v.2-u.2+1) from
      Prod.ext rfl (by simp; ring)]
    exact h
  · refine ⟨.xy,(u.1+1,u.2-1),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inl ?_⟩ <;> simp [first,second,coord]
    rw [mem_boxAt,mem_box,show v-(u.1+1,u.2-1)=(v.1-u.1-1,v.2-u.2+1) from
      Prod.ext (by simp; ring) (by simp; ring)]
    exact h
  · refine ⟨.xy,(u.1-1,u.2+1),?_,?_⟩
    · unfold Slide; refine ⟨?_,Or.inr ?_⟩ <;> simp [first,second,coord]
    rw [mem_boxAt,mem_box,show v-(u.1-1,u.2+1)=(v.1-u.1+1,v.2-u.2-1) from
      Prod.ext (by simp; ring) (by simp; ring)]
    exact h

theorem deep_box (C : Charts S V τ A T center blocked)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (local₂ : ∀ r, SecondRing (C r))
    {u : Pt} (hu : u ∈ T) {n : ℕ} (dp : Deep S V τ n (center u)) :
    boxAt u n ⊆ T := by
  induction n generalizing u with
  | zero =>
    intro v hv
    rw [mem_boxAt,mem_box] at hv
    simp only [inBox,inside,Prod.fst_sub,Prod.snd_sub] at hv
    have e : v = u := Prod.ext (by omega) (by omega)
    exact e.symm ▸ hu
  | succ n ih =>
    intro v hv
    rcases hex_step hv with rfl|⟨r,w,side,near⟩
    · exact hu
    obtain ⟨hw,dw⟩ := extend_one (C r) cut good (APGeoRoom.propagate cut good rooms)
      through coh (local₂ r) hu side dp
    exact ih hw dw near

/-- One coordinate system per physical orbit signature. Its occupied
integer centers need not be contiguous. -/
structure System (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (g : Name) where
  T : Finset Pt
  center : Pt → Set Point
  blocked : View → Pt → Prop
  charts : Charts S V τ A T center blocked
  key : signature charts = g
  aligned : Aligned charts
  ring₂ : ∀ r, SecondRing (charts r)

def Presented (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (D : Finset (Set Point)) :=
  ∀ g ∈ D.image (nameAt S τ A), ∃ c : System S V τ A g,
    ∀ l ∈ D, nameAt S τ A l = g → ∃ u ∈ c.T, c.center u = l

theorem disk_bound (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (sys : Presented S V τ A D)
    (deep : ∀ l ∈ D, Deep S V τ h l) :
    D.card ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) := by
  let G := D.image (nameAt S τ A)
  choose C hc using sys
  let T := fun g => if hg : g ∈ G then (C g hg).T else ∅
  let L := fun g => if hg : g ∈ G then (C g hg).center else fun _ => ∅
  let B := fun g => if hg : g ∈ G then (C g hg).blocked else fun _ _ => False
  let J := fun g => (T g).filter fun u => L g u ∈ D
  have cal (g : Name) (hg : g ∈ G) : ∃ c : Charts S V τ A (T g) (L g) (B g),
      signature c = g ∧ Aligned c ∧ ∀ r, SecondRing (c r) := by
    unfold T L B
    rw [dite_eq_left hg,dite_eq_left hg,dite_eq_left hg]
    exact ⟨(C g hg).charts,(C g hg).key,(C g hg).aligned,(C g hg).ring₂⟩
  choose chart names sync ring₂ using cal
  have sub : D ⊆ G.biUnion fun g => (J g).image (L g) := by
    intro l hl
    let g := nameAt S τ A l
    have hg : g ∈ G := mem_image_of_mem _ hl
    obtain ⟨u,hu,eq⟩ := hc g hg l hl rfl
    refine mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨u,?_,?_⟩⟩
    · simp only [J,T,L,dite_eq_left hg,mem_filter,eq]
      exact ⟨hu,hl⟩
    · simpa only [L,dite_eq_left hg] using eq
  have grid : ∀ g ∈ G, ∀ u ∈ J g, boxAt u h ⊆ T g := by
    intro g hg u hu
    obtain ⟨m,n⟩ := mem_filter.mp hu
    exact deep_box (chart g hg) cut good rooms through coh (ring₂ g hg) m (deep _ n)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun g _ => card_image_le)).trans
    (named_bound G T J L B h large grid chart names sync cut good rooms through)

#print axioms nearer
#print axioms hex_step
#print axioms deep_box
#print axioms disk_bound

end
end OrchardAudit86.Anchor
