import research.phase86.GPArcRadial

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

/-- A section belongs to a single slot among the roots in the same strip.
It can be arbitrarily thinned without changing the slot. -/
def Section (U : Finset Point) : Prop :=
  ∃ (G : Graph) (a b : ℝ) (k : ℕ), ∀ p ∈ U,
    k < (G.toFibre.roots a b p.1).card ∧ G.toFibre.slot a b k p.1 = p.2

theorem Section.subset {U V : Finset Point} (h : Section V) (sub : U ⊆ V) :
    Section U := by
  obtain ⟨G,a,b,k,h⟩ := h
  exact ⟨G,a,b,k,fun p hp => h p (sub hp)⟩

theorem Section.inj {U : Finset Point} (h : Section U) :
    Set.InjOn (fun p : Point => p.1) ↑U := by
  obtain ⟨G,a,b,k,h⟩ := h
  intro p hp q hq he
  change p.1 = q.1 at he
  exact Prod.ext he (by rw [← (h p hp).2,← (h q hq).2,he])

theorem Section.samples {U : Finset Point} (h : Section U) :
    ∃ q : ℕ → Point, (∀ i < U.card, q i ∈ U) ∧ (∀ p ∈ U, ∃ i < U.card, q i = p) ∧
      (∀ i j, i < j → j < U.card → (q i).1 < (q j).1) ∧
      ∀ N < U.card, Track q N := by
  obtain ⟨q,hi,hin,hs,hm⟩ := Orchard.RealRows.TheoremC.samples U
  refine ⟨q,hin,hs,?_,?_⟩
  · intro i j hij hj
    have hi' := hij.trans hj
    exact (hm hij.le).lt_of_ne (fun he =>
      hij.ne (hi (mem_range.mpr hi') (mem_range.mpr hj) (h.inj (hin i hi') (hin j hj) he)))
  · intro N hN
    obtain ⟨G,a,b,k,h⟩ := h
    exact ⟨hm,G,a,b,k,fun i hi => h _ (hin i (hi.trans_lt hN))⟩

theorem sections {S X : Finset Point} (h : Support S X) :
    ∃ R : Point → ℕ, (∀ p ∈ X, R p < 3) ∧
      ∀ k, Section (X.filter (fun p => R p = k)) := by
  obtain ⟨G,hG⟩ := realize h
  obtain ⟨b,hb⟩ := (S.image Prod.snd).exists_le
  obtain ⟨a,ha⟩ := (S.image fun p => -p.2).exists_le
  have roots (p : Point) (hp : p ∈ X) : p.2 ∈ G.toFibre.roots (-a) b p.1 := by
    have hd := h.sub hp
    have hz : G.f p.1 p.2 = 0 := by
      rw [hG] at hp
      exact (mem_filter.mp hp).2
    exact G.toFibre.mem.mpr ⟨⟨neg_le.mp (ha _ (mem_image_of_mem _ hd)),
      hb _ (mem_image_of_mem _ hd)⟩,hz⟩
  have rep (p : Point) (hp : p ∈ X) := G.toFibre.represents (roots p hp)
  choose! R hr hs using rep
  refine ⟨R,hr,fun k => ⟨G,-a,b,k,?_⟩⟩
  intro p hp'
  obtain ⟨hp,hk⟩ := mem_filter.mp hp'
  subst k
  refine ⟨?_,hs p hp⟩
  have hm := (G.toFibre.mem.mp (roots p hp)).1.2
  exact (Fibre.slot_le (le_refl b)).mp (by rw [hs p hp]; exact hm)

#print axioms Section.subset
#print axioms Section.inj
#print axioms Section.samples
#print axioms sections

end
end OrchardAudit86.GP.Arc
