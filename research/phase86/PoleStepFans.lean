import research.phase86.PoleStepDisk
/-! Both actual neighboring columns, including control of every partner
by the two additional sum-zero triples. -/
open Orchard Finset
namespace OrchardAudit86.GP.Local
open PoleStep
open scoped Classical
noncomputable section
variable {A : Type} {s : Sweep.Lines A} {X : Point}

theorem TrueAt.partners {p q r : A} (h : TrueAt s X p q r) (inj : Set.InjOn s.m ↑s.labels)
    {t : A} (ht : t ∈ s.labels) (hne : t ≠ q) (he : s.angle q t = s.angle q p) :
    t = p ∨ t = r := by
  have ne : s.m t ≠ s.m q := fun e => hne (inj ht (mem_filter.mp h.mem.2.1).1 e)
  have hh : s.angle q t = X.1 := he.trans h.read_angle
  unfold Sweep.Lines.angle at hh
  have e := (div_eq_iff (sub_ne_zero.mpr ne)).mp hh
  have hq := (mem_filter.mp h.mem.2.1).2
  have hm : t ∈ s.hits X.1 X.2 := by
    refine mem_filter.mpr ⟨ht,?_⟩
    unfold Sweep.Lines.y at hq ⊢
    linear_combination hq - e
  rw [h.1] at hm
  simpa [hne] using hm

def FanData (s : Sweep.Lines A) (p : A) (x u : Point) : Prop :=
  ∃ q ∈ s.fiber p x, ∃ l ∈ s.fiber p u, ∃ r ∈ s.fiber p u,
    Neighbors (s.allAngles q) x.1 (s.angle q l) ∧
    Neighbors (s.allAngles q) x.1 (s.angle q r) ∧ s.angle q l ≠ s.angle q r ∧
    ∀ a ∈ s.labels, a ≠ q →
      (s.angle q a = s.angle q l ∨ s.angle q a = s.angle q r) →
      a ∈ s.fiber p u ∨ ∃ t : Point, p ∈ s.hits t.1 t.2 ∧
        a ∈ s.fiber p t ∧ (s.hits t.1 t.2).card = 3

namespace Disk
variable {u : A × Point} {Y Z : Point} (D : Disk s u X Y Z)

theorem other {i : ℤ} (hi : short i) (hne : i ≠ 0)
    (inj : Set.InjOn s.m ↑s.labels)
    {a : A} (ha : a ∈ s.labels) (hqa : a ≠ D.q 0)
    (he : s.angle (D.q 0) a = s.angle (D.q 0) (D.p i)) :
    a ∈ s.fiber (D.p 0) u.2 ∨ ∃ t : Point, D.p 0 ∈ s.hits t.1 t.2 ∧
      a ∈ s.fiber (D.p 0) t ∧ (s.hits t.1 t.2).card = 3 := by
  obtain ⟨_,h⟩ := D.triple i 0 hi (by decide) (by unfold short at *; omega)
  rw [sub_zero] at h
  rcases h.partners inj ha hqa he with e|e
  · subst a
    exact .inl (mem_erase.mpr ⟨fun eq => hne (D.p_inj i 0 hi (by decide) eq),D.p_mem i hi⟩)
  subst a
  obtain ⟨t,ht⟩ := D.triple 0 i (by decide) hi (by unfold short at *; omega)
  rw [neg_zero,zero_sub] at ht
  exact .inr ⟨t,ht.mem.1,mem_erase.mpr ⟨ht.2.2.1.symm,ht.mem.2.2⟩,ht.card⟩

include D in
theorem fan_data (inj : Set.InjOn s.m ↑s.labels) : FanData s u.1 X u.2 := by
  rw [← D.zero]
  have hm := D.middle
  have l := (D.adjacent (-1) (by decide) (by decide)).symm
  have r := D.adjacent 0 (by decide) (by decide)
  change Neighbors _ (s.angle (D.q 0) (D.p 0)) (s.angle (D.q 0) (D.p (-1))) at l
  rw [hm.read_angle] at l r
  refine ⟨D.q 0,mem_erase.mpr ⟨hm.2.1.symm,hm.mem.2.1⟩,
    D.p (-1),mem_erase.mpr ⟨?_,D.p_mem _ (by decide)⟩,
    D.p 1,mem_erase.mpr ⟨?_,D.p_mem _ (by decide)⟩,
    l,r,D.time_inj (-1) 1 (by decide) (by decide) (by decide),?_⟩
  · exact fun eq => absurd (D.p_inj _ _ (by decide) (by decide) eq) (by decide)
  · exact fun eq => absurd (D.p_inj _ _ (by decide) (by decide) eq) (by decide)
  intro a ha ne e
  rcases e with e|e
  · exact D.other (i := -1) (by decide) (by decide) inj ha ne e
  · exact D.other (i := 1) (by decide) (by decide) inj ha ne e

end Disk
#print axioms TrueAt.partners
#print axioms Disk.other
#print axioms Disk.fan_data
end
end OrchardAudit86.GP.Local
