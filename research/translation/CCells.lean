import research.translation.CRealGraphs

/-! A finite rectangular cell count, independent of the spacing of the
cuts. The same sorted slots used for incidences control all cells. -/
noncomputable section
open scoped Classical Topology
open Filter Finset
namespace Orchard.RealRows.TheoremC

def signature (D : Finset ℝ) (p : Point) :=
  (D.filter (fun x => p.1 ≤ x),D.filter (fun y => p.2 ≤ y))

private def region (E : Finset ℝ) (x : ℝ) :=
  (E.filter fun t => t < x).card + (E.filter fun t => t ≤ x).card

private theorem between {E : Finset ℝ} {x y : ℝ} (h : x < y)
    (eq : region E x = region E y) : ∀ t ∈ Set.Icc x y, t ∉ E := by
  intro t ht he
  obtain ⟨a,b⟩ := ht
  have sub : E.filter (fun u => u < x) ⊆ E.filter (fun u => u < y) :=
    fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h⟩
  have sub' : E.filter (fun u => u ≤ x) ⊆ E.filter (fun u => u ≤ y) :=
    fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h.le⟩
  unfold region at eq
  have := card_le_card sub
  have := card_le_card sub'
  rcases b.eq_or_lt with rfl|b
  · have en := eq_of_subset_of_card_le sub' (by omega)
    have hx : t ∈ E.filter (fun u => u ≤ t) := mem_filter.mpr ⟨he,le_rfl⟩
    rw [← en] at hx
    exact h.not_ge (mem_filter.mp hx).2
  · have en := eq_of_subset_of_card_le sub (by omega)
    have hx : t ∈ E.filter (fun u => u < y) := mem_filter.mpr ⟨he,b⟩
    rw [← en] at hx
    exact a.not_gt (mem_filter.mp hx).2

private theorem horizontal_cut {g : Fibre} {a b l r m : ℝ} (k : ℕ) (hm : m ≤ b)
    (hl : l ≤ r) (h : ∀ t ∈ Set.Icc l r, g.Safe a b t ∧ g.f t m ≠ 0) :
    g.slot a b k l ≤ m ↔ g.slot a b k r ≤ m := by
  have hc : ContinuousOn (fun t => (g.roots a m t).card) (Set.Icc l r) := by
    intro t ht
    obtain ⟨hs,he⟩ := h t ht
    apply ContinuousAt.continuousWithinAt
    apply tendsto_nhds_of_eventually_eq
    apply g.stable hs.left he
    intro y hy
    obtain ⟨⟨e1,e2⟩,e3⟩ := g.mem.mp hy
    exact hs.simple _ (g.mem.mpr ⟨⟨e1,e2.trans hm⟩,e3⟩)
  have he := isPreconnected_Icc.constant hc (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl)
  rw [Fibre.slot_le hm,Fibre.slot_le hm,he]

theorem Graph.cells (g : Graph) (D : Finset ℝ) (A : Finset Point)
    (ha : ∀ p ∈ A, g.f p.1 p.2 = 0) :
    (A.image (signature D)).card ≤ 75 + 24*D.card := by
  obtain ⟨a,hlo⟩ := (A.image fun p => -p.2).exists_le
  obtain ⟨b,hhi⟩ := (A.image Prod.snd ∪ D).exists_le
  have box (p) (hp : p ∈ A) : p.2 ∈ Set.Icc (-a) b :=
    ⟨neg_le.mp (hlo _ (mem_image_of_mem _ hp)),hhi _ (mem_union_left _ (mem_image_of_mem _ hp))⟩
  choose H hc hh using g.shape.horizontal
  obtain ⟨L,hl,hs⟩ := g.exceptions (-a) b
  let E := L ∪ D ∪ D.biUnion H
  have size : E.card ≤ 12 + 4*D.card := by
    have he : (D.biUnion H).card ≤ D.card*3 :=
      card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun i _ => hc i))
    have := card_union_le L D
    have := card_union_le (L ∪ D) (D.biUnion H)
    unfold E
    omega
  have pick (p : Point) : ∃ k : ℕ, k < 3 ∧
      (p ∈ A → g.toFibre.slot (-a) b k p.1 = p.2) := by
    by_cases h : p ∈ A
    · obtain ⟨k,hk,he⟩ := g.toFibre.represents (g.toFibre.mem.mpr ⟨box p h,ha p h⟩)
      exact ⟨k,hk,fun _ => he⟩
    exact ⟨0,by decide,fun e => (h e).elim⟩
  choose k hk hslot using pick
  let tag := fun p : Point => (k p,region E p.1)
  have same (p) (hp : p ∈ A) (q) (hq : q ∈ A) (e : tag p = tag q) (le : p.1 ≤ q.1) :
      signature D p = signature D q := by
    have h1 : k p = k q := congrArg Prod.fst e
    have h2 : region E p.1 = region E q.1 := congrArg Prod.snd e
    have y := hslot p hp
    rw [h1] at y
    rcases le.eq_or_lt with eq|lt
    · rw [eq,hslot q hq] at y
      exact congrArg _ (Prod.ext eq y.symm)
    have sep := between lt h2
    apply Prod.ext
    · apply Finset.ext
      intro t
      simp only [signature,mem_filter]
      exact and_congr_right fun ht => ⟨fun h => le_of_not_gt fun h' =>
        sep t ⟨h,h'.le⟩ (mem_union_left _ (mem_union_right _ ht)),lt.le.trans⟩
    · apply Finset.ext
      intro t
      simp only [signature,mem_filter]
      apply and_congr_right
      intro ht
      rw [← y,← hslot q hq]
      apply horizontal_cut _ (hhi t (mem_union_right _ ht)) lt.le
      intro x hx
      exact ⟨hs x (fun e => sep _ hx (mem_union_left _ (mem_union_left _ e))),
        fun e => sep _ hx (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,(hh t x).mpr e⟩))⟩
  have hi : (A.image (signature D)).card ≤ (A.image tag).card := by
    have pre (s) (h : s ∈ A.image (signature D)) := mem_image.mp h
    choose f hf he using pre
    apply card_le_card_of_injective (f := fun s : A.image (signature D) =>
      (⟨tag (f s s.2),mem_image_of_mem _ (hf _ s.2)⟩ : A.image tag))
    intro s t e
    have h : tag (f s s.2) = tag (f t t.2) := congrArg Subtype.val e
    apply Subtype.ext
    rw [← he s s.2,← he t t.2]
    rcases le_total (f s s.2).1 (f t t.2).1 with u|u
    · exact same _ (hf _ _) _ (hf _ _) h u
    exact (same _ (hf _ _) _ (hf _ _) h.symm u).symm
  have sub : A.image tag ⊆ range 3 ×ˢ range (2*E.card+1) := by
    intro i h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    refine mem_product.mpr ⟨mem_range.mpr (hk p),mem_range.mpr ?_⟩
    change region E p.1 < _
    unfold region
    have := card_filter_le E (fun t => t < p.1)
    have := card_filter_le E (fun t => t ≤ p.1)
    omega
  apply (hi.trans (card_le_card sub)).trans
  rw [card_product,card_range,card_range]
  omega

#print axioms Graph.cells
end Orchard.RealRows.TheoremC
