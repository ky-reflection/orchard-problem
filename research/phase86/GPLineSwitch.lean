import research.translation.SweepMovement

/-! A sampled real branch crosses the side of any affine line only
    constantly many times. Missing slots are excluded from the test.
    All comparisons are strict, including at actual coincidences. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC Filter
open scoped Classical Topology
noncomputable section

variable {g : Fibre} {a b x : ℝ}

theorem cut_stable {m : ℝ} (hm : m ≤ b) (hn : g.f x m ≠ 0)
    (e : g.Safe a b x) (k : ℕ) :
    ∀ᶠ u in 𝓝 x, g.slot a b k u ≤ m ↔ g.slot a b k x ≤ m := by
  have hs : g.Simple a m x := by
    intro y hy
    obtain ⟨⟨l,r⟩,eq⟩ := g.mem.mp hy
    exact e.simple _ (g.mem.mpr ⟨⟨l,r.trans hm⟩,eq⟩)
  filter_upwards [g.stable e.left hn hs] with u hu
  rw [Fibre.slot_le hm,Fibre.slot_le hm,hu]

theorem strict_lt {k : ℕ} {z : ℝ → ℝ} (e : g.Safe a b x)
    (hk : k < (g.roots a b x).card) (hz : ContinuousAt z x)
    (h : g.slot a b k x < z x) : ∀ᶠ u in 𝓝 x, g.slot a b k u < z u := by
  have hh := g.mem.mp (Fibre.present hk)
  have hb : g.slot a b k x < b :=
    hh.1.2.lt_of_ne (fun he => e.right (he ▸ hh.2))
  obtain ⟨m,⟨hl,hr⟩,hne⟩ := (Set.Ioo_infinite (lt_min hb h)).exists_notMem_finset
    (g.roots a b x)
  have hmb := (lt_min_iff.mp hr).1.le
  have hn : g.f x m ≠ 0 := fun he => hne (g.mem.mpr ⟨⟨hh.1.1.trans hl.le,hmb⟩,he⟩)
  have hm : ∀ᶠ u in 𝓝 x, m < z u := continuousAt_const.eventually_lt hz (lt_min_iff.mp hr).2
  filter_upwards [hm,cut_stable hmb hn e k] with u hu h'
  exact (h'.mpr hl.le).trans_lt hu

theorem strict_gt {k : ℕ} {z : ℝ → ℝ} (e : g.Safe a b x)
    (hk : k < (g.roots a b x).card) (hz : ContinuousAt z x)
    (h : z x < g.slot a b k x) : ∀ᶠ u in 𝓝 x, z u < g.slot a b k u := by
  have hh := g.mem.mp (Fibre.present hk)
  have ha : a < g.slot a b k x :=
    hh.1.1.lt_of_ne (fun he => e.left (he.symm ▸ hh.2))
  obtain ⟨m,⟨hl,hr⟩,hne⟩ := (Set.Ioo_infinite (max_lt ha h)).exists_notMem_finset
    (g.roots a b x)
  have hmb := hr.le.trans hh.1.2
  have hn : g.f x m ≠ 0 := fun he => hne (g.mem.mpr ⟨⟨(max_lt_iff.mp hl).1.le,hmb⟩,he⟩)
  have hm : ∀ᶠ u in 𝓝 x, z u < m := hz.eventually_lt continuousAt_const (max_lt_iff.mp hl).2
  filter_upwards [hm,cut_stable hmb hn e k] with u hu h'
  exact hu.trans (lt_of_not_ge fun he => hr.not_ge (h'.mp he))

theorem affine_exceptions (G : Graph) (m c : ℝ) :
    ∃ E : Finset ℝ, E.card ≤ 3 ∧ ∀ x ∉ E, G.f x (m*x+c) ≠ 0 := by
  have bound (T : Finset ℝ) (ht : ∀ x ∈ T, G.f x (m*x+c) = 0) : T.card ≤ 3 := by
    let val := fun x : ℝ => (x,m*x+c)
    rw [← card_image_of_injective T (show Function.Injective val from
      fun _ _ he => congrArg Prod.fst he)]
    apply G.shape.line (linearLine (-m) 1 c)
      (isLine_iff_linear.mpr ⟨-m,1,c,.inr one_ne_zero,rfl⟩)
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact ht _ hx
    · intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      rw [mem_linearLine]
      simp only [val]
      ring
  obtain ⟨E,he,h⟩ := bounded_set _ _ bound
  exact ⟨E,he,fun x hx eq => hx ((h x).mpr eq)⟩

theorem constant_on {P : ℝ → Prop} {l r : ℝ} (hl : l ≤ r)
    (safe : ∀ x ∈ Set.Icc l r, ∀ᶠ u in 𝓝 x, P u ↔ P x) : P l ↔ P r := by
  let f := fun t => if P t then (1 : ℕ) else 0
  have hc : ContinuousOn f (Set.Icc l r) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [safe t ht] with u hu
    simp only [f,hu]
  have h := isPreconnected_Icc.constant hc (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl)
  unfold f at h
  split_ifs at h <;> simp_all

#print axioms cut_stable
#print axioms strict_lt
#print axioms strict_gt
#print axioms affine_exceptions
#print axioms constant_on
end
end OrchardAudit86.GP.Arc
