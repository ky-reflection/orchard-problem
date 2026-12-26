import research.phase86.AnchorTraces

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop}

theorem box_from_trace (C : Charts S V τ A T center blocked)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (through : Through S V A)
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
    obtain ⟨hw,dw⟩ := extend_one (C r) cut good prop
      through coh (local₂ r) hu side dp
    exact ih hw dw near

theorem local_of_trace (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (localData : ∀ l ∈ D, AtLine S V τ A l)
    (deep : ∀ l ∈ D, Deep S V τ h l) :
    D.card ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) := by
  unfold AtLine at localData
  choose! t m b cover frame using localData
  let G := D.image fun l => (t l).image (m l)
  have ex : ∀ g ∈ G, ∃ (T : Finset Pt) (L : Pt → Set Point) (B : View → Pt → Prop),
      g = T.image L ∧
      ∃ C : Charts S V τ A T L B, Aligned C ∧ Faithful C ∧ ∀ r, SecondRing (C r) := by
    intro g hg
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hg
    exact ⟨t l,m l,b l,rfl,frame l hl⟩
  choose! T L B eq ch using ex
  choose C sync rd next using ch
  let J := fun g => (T g).filter fun u => L g u ∈ D
  have sub : D ⊆ G.biUnion fun g => (J g).image (L g) := by
    intro l hl
    let g := (t l).image (m l)
    have hg : g ∈ G := mem_image_of_mem _ hl
    have h : l ∈ (T g).image (L g) := (eq g hg) ▸ cover l hl
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,e.symm ▸ hl⟩,e⟩⟩
  have grid : ∀ g ∈ G, ∀ u ∈ J g, boxAt u h ⊆ T g := by
    intro g hg u hu
    obtain ⟨m',n⟩ := mem_filter.mp hu
    exact box_from_trace (C g hg) cut good prop through coh (next g hg) m' (deep _ n)
  have inj := disjoint_images G T L B eq C sync rd cut good coh
  rcases G.eq_empty_or_nonempty with he|hne
  · have h0 := card_le_card sub
    simp [he] at h0
    simp [h0]
  obtain ⟨owner,ho⟩ := owner_exists hne inj
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun g _ => card_image_le)).trans
    (ap_bound G T J B h (fun p w => owner (columnLine S τ p w)) large grid
      (fun g hg r => (C g hg r).chart cut good) cut good prop through
      (fun g hg => APGeo.actual_rows (C g hg) cut good owner (ho g hg)))

theorem trace_bound (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (sp : Orchard.Dual.Spans S) (trace : Traced S V τ A)
    (localData : ∀ l ∈ D, AtLine S V τ A l) (sub : D ⊆ V) :
    D.card ≤ price h * (2*defects S + 6*(tripleLines S \ V).card) := by
  let W := thick S V τ h
  have one := local_of_trace (D ∩ W) h large cut good (traced_propagate sp good trace)
    (traced_through good trace) (traced_coherent sp good trace)
    (fun l hl => localData l (mem_inter.mp hl).1)
    (fun _ hl => (mem_filter.mp (mem_inter.mp hl).2).2)
  have two : (D \ W).card ≤ (tripleLines S \ W).card :=
    card_le_card fun _ m => mem_sdiff.mpr
      ⟨good (sub (mem_sdiff.mp m).1),(mem_sdiff.mp m).2⟩
  have b := depth_budget cut V h
  unfold price
  rw [add_mul,← card_inter_add_card_sdiff D W]
  exact Nat.add_le_add one (two.trans ((by omega :
    (tripleLines S \ W).card ≤ 2*defects S + 6*(tripleLines S \ W).card).trans b))

#print axioms box_from_trace
#print axioms local_of_trace
#print axioms trace_bound
end
end OrchardAudit86.Anchor
