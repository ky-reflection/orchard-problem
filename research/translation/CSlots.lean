import research.translation.CFibres

/-! Three sorted slots per trace suffice. Missing roots all take the
same value above the box. At ordinary abscissas every comparison of
slots is locally constant, including comparisons between absent slots. -/
noncomputable section
open scoped Classical Topology
open Filter Finset
namespace Orchard.RealRows.TheoremC.Fibre
variable {a b x : ℝ} {g h : Fibre} {k j : ℕ}

def slot (g : Fibre) (a b : ℝ) (k : ℕ) (x : ℝ) :=
  if hk : k < (g.roots a b x).card then (g.roots a b x).orderEmbOfFin rfl ⟨k,hk⟩ else b+1

theorem present (hk : k < (g.roots a b x).card) : g.slot a b k x ∈ g.roots a b x := by
  rw [slot,dite_eq_left hk]
  exact orderEmbOfFin_mem _ _ _

theorem represents (g : Fibre) {y : ℝ} (hy : y ∈ g.roots a b x) :
    ∃ k < 3, g.slot a b k x = y := by
  have he : y ∈ Set.range ((g.roots a b x).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hy
  obtain ⟨k,rfl⟩ := he
  exact ⟨k,k.2.trans_le (g.size a b x),by simp [slot,k.2]⟩

theorem sound {y : ℝ} (hy : y ≤ b) (he : g.slot a b k x = y) : g.f x y = 0 := by
  by_cases hk : k < (g.roots a b x).card
  · rw [← he]
    exact (g.mem.mp (present hk)).2
  rw [slot,dite_eq_right hk] at he
  linarith

theorem slot_le {c : ℝ} (hc : c ≤ b) :
    g.slot a b k x ≤ c ↔ k < (g.roots a c x).card := by
  let A := g.roots a b x
  let B := g.roots a c x
  have sub : B ⊆ A := by
    intro t ht
    obtain ⟨⟨l,r⟩,e⟩ := g.mem.mp ht
    exact g.mem.mpr ⟨⟨l,r.trans hc⟩,e⟩
  let f := A.orderEmbOfFin rfl
  by_cases hk : k < A.card
  · rw [slot,dite_eq_left hk]
    change f ⟨k,hk⟩ ≤ c ↔ k < B.card
    constructor
    · intro he
      let u : ℕ → ℝ := fun i => if hi : i < A.card then f ⟨i,hi⟩ else 0
      have hj (i) (hi : i ∈ range (k+1)) : i < A.card := (mem_range.mp hi).trans_le hk
      have he' : (range (k+1)).card ≤ B.card := by
        apply card_le_card_of_injOn u
        · intro i hi
          have h1 := hj i hi
          have h2 := f.monotone (show (⟨i,h1⟩ : Fin A.card) ≤ ⟨k,hk⟩ from
            Nat.le_of_lt_succ (mem_range.mp hi))
          have hm : f ⟨i,h1⟩ ∈ A := orderEmbOfFin_mem _ _ _
          obtain ⟨⟨l,_⟩,e⟩ := g.mem.mp hm
          unfold u
          rw [dite_eq_left h1]
          exact g.mem.mpr ⟨⟨l,h2.trans he⟩,e⟩
        · intro i hi j hj' e
          unfold u at e
          rw [dite_eq_left (hj i hi),dite_eq_left (hj j hj')] at e
          exact congrArg Fin.val (f.injective e)
      simpa using he'
    · intro he
      by_contra! bad
      let u := fun i => if hi : i < A.card then f ⟨i,hi⟩ else 0
      have hu : B.card ≤ ((range k).image u).card := by
        apply card_le_card
        intro t ht
        have hh : t ∈ Set.range f := by rw [show Set.range f = ↑A from range_orderEmbOfFin A rfl]; exact sub ht
        obtain ⟨i,rfl⟩ := hh
        have hlt : f i < f ⟨k,hk⟩ := (g.mem.mp ht).1.2.trans_lt bad
        exact mem_image.mpr ⟨i,mem_range.mpr (show i.val < k from f.lt_iff_lt.mp hlt),
          by simp [u,i.2]⟩
      exact he.not_ge (hu.trans (card_image_le.trans (card_range k).le))
  · rw [slot,dite_eq_right hk]
    have hh := card_le_card sub
    exact iff_of_false (by linarith) (fun e => hk (e.trans_le hh))

structure Safe (g : Fibre) (a b x : ℝ) : Prop where
  left : g.f x a ≠ 0
  right : g.f x b ≠ 0
  simple : g.Simple a b x

theorem Safe.count (e : g.Safe a b x) :
    ∀ᶠ u in 𝓝 x, (g.roots a b u).card = (g.roots a b x).card :=
  g.stable e.left e.right e.simple

private theorem cut {m : ℝ} (hm : m ≤ b) (hn : g.f x m ≠ 0) (e : g.Safe a b x) (k : ℕ) :
    ∀ᶠ u in 𝓝 x, g.slot a b k u ≤ m ↔ g.slot a b k x ≤ m := by
  have hs : g.Simple a m x := by
    intro y hy
    obtain ⟨⟨l,r⟩,eq⟩ := g.mem.mp hy
    exact e.simple _ (g.mem.mpr ⟨⟨l,r.trans hm⟩,eq⟩)
  filter_upwards [g.stable e.left hn hs] with u hu
  rw [slot_le hm,slot_le hm,hu]

theorem lt_stable (eg : g.Safe a b x) (eh : h.Safe a b x)
    (e : g.slot a b k x < h.slot a b j x) :
    ∀ᶠ t in 𝓝 x, g.slot a b k t < h.slot a b j t := by
  by_cases hj : j < (h.roots a b x).card
  · have ub := (h.mem.mp (present hj)).1.2
    obtain ⟨m,⟨l,r⟩,nm⟩ := (Set.Ioo_infinite e).exists_notMem_finset
      (g.roots a b x ∪ h.roots a b x)
    have mk : g.slot a b k x ∈ g.roots a b x := present ((slot_le (le_refl b)).mp (e.le.trans ub))
    have hm : m ∈ Set.Icc a b := ⟨(g.mem.mp mk).1.1.trans l.le,r.le.trans ub⟩
    have ng : g.f x m ≠ 0 := fun h => nm (mem_union_left _ (g.mem.mpr ⟨hm,h⟩))
    have nh : h.f x m ≠ 0 := fun e => nm (mem_union_right _ (h.mem.mpr ⟨hm,e⟩))
    filter_upwards [cut hm.2 ng eg k,cut hm.2 nh eh j] with t gt ht
    exact (gt.mpr l.le).trans_lt (lt_of_not_ge (fun e => r.not_ge (ht.mp e)))
  · have hk : k < (g.roots a b x).card := by
      by_contra hk
      rw [slot,dite_eq_right hk,slot,dite_eq_right hj] at e
      exact lt_irrefl _ e
    filter_upwards [eg.count,eh.count] with t gt ht
    have hp : k < (g.roots a b t).card := gt.symm ▸ hk
    have hq : ¬ j < (h.roots a b t).card := ht.symm ▸ hj
    have hle := (g.mem.mp (present hp)).1.2
    conv => rhs; unfold slot; rw [dite_eq_right hq]
    exact hle.trans_lt (by linarith)

theorem eq_stable (eg : g.Safe a b x) (eh : h.Safe a b x)
    (sep : g = h ∨ ∀ y, g.f x y = 0 → h.f x y ≠ 0)
    (eq : g.slot a b k x = h.slot a b j x) :
    ∀ᶠ t in 𝓝 x, g.slot a b k t = h.slot a b j t := by
  by_cases hk : k < (g.roots a b x).card
  · have hk' := g.mem.mp (present hk)
    have hj : j < (h.roots a b x).card := (slot_le (le_refl b)).mp (eq ▸ hk'.1.2)
    rcases sep with rfl|e
    · rw [slot,dite_eq_left hk,slot,dite_eq_left hj] at eq
      have e : k = j := congrArg Fin.val (((g.roots a b x).orderEmbOfFin rfl).injective eq)
      subst j
      exact Eventually.of_forall fun _ => rfl
    · exact False.elim (e _ hk'.2 (eq.symm ▸ (h.mem.mp (present hj)).2))
  · have hj : ¬ j < (h.roots a b x).card := by
      intro hj
      have hb := (h.mem.mp (present hj)).1.2
      rw [slot,dite_eq_right hk] at eq
      linarith
    filter_upwards [eg.count,eh.count] with t gt ht
    have hp : ¬ k < (g.roots a b t).card := gt.symm ▸ hk
    have hq : ¬ j < (h.roots a b t).card := ht.symm ▸ hj
    rw [slot,dite_eq_right hp,slot,dite_eq_right hq]

def ahead (g h : Fibre) (a b : ℝ) (k j : ℕ) (p : Prop) (x : ℝ) :=
  g.slot a b k x < h.slot a b j x ∨ g.slot a b k x = h.slot a b j x ∧ p

theorem compare_stable (eg : g.Safe a b x) (eh : h.Safe a b x)
    (sep : g = h ∨ ∀ y, g.f x y = 0 → h.f x y ≠ 0) (k j : ℕ) (p : Prop) :
    ∀ᶠ t in 𝓝 x, ahead g h a b k j p t ↔ ahead g h a b k j p x := by
  unfold ahead
  rcases lt_trichotomy (g.slot a b k x) (h.slot a b j x) with e|e|e
  · exact (lt_stable eg eh e).mono fun _ et => iff_of_true (.inl et) (.inl e)
  · filter_upwards [eq_stable eg eh sep e] with t ht
    simp only [e,ht,lt_self_iff_false]
  · filter_upwards [lt_stable eh eg e] with t ht
    exact iff_of_false (fun r => ht.not_ge (r.elim le_of_lt fun f => f.1.le))
      (fun r => e.not_ge (r.elim le_of_lt fun f => f.1.le))

theorem compare_interval {l r : ℝ} (hl : l ≤ r)
    (safe : ∀ x ∈ Set.Icc l r, g.Safe a b x ∧ h.Safe a b x ∧
      (g = h ∨ ∀ y, g.f x y = 0 → h.f x y ≠ 0)) (k j : ℕ) (p : Prop) :
    ahead g h a b k j p l ↔ ahead g h a b k j p r := by
  let f := fun t => if ahead g h a b k j p t then (1 : ℕ) else 0
  have hc : ContinuousOn f (Set.Icc l r) := by
    intro t ht
    obtain ⟨hg,hh,hs⟩ := safe t ht
    apply ContinuousAt.continuousWithinAt
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [compare_stable hg hh hs k j p] with u hu
    simp only [f,hu]
  have h := isPreconnected_Icc.constant hc (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl)
  unfold f at h
  split_ifs at h <;> simp_all

#print axioms compare_interval

end Orchard.RealRows.TheoremC.Fibre
