import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-! Local constancy of vertical fibre counts in a fixed compact strip.
The divided difference is continuous even at equal arguments. No
hypothesis on the degree of a specialised polynomial is required. -/
noncomputable section
open scoped Classical Topology
open Filter Finset

namespace Orchard.RealRows.TheoremC

theorem bounded_set {α : Type} (P : α → Prop) (n : ℕ)
    (h : ∀ A : Finset α, (∀ a ∈ A, P a) → A.card ≤ n) :
    ∃ A : Finset α, A.card ≤ n ∧ ∀ a, a ∈ A ↔ P a := by
  have hf : {a | P a}.Finite := by
    by_contra hinf
    obtain ⟨A,ha,he⟩ := Set.Infinite.exists_subset_card_eq hinf (n+1)
    have := h A fun _ hx => ha hx
    omega
  obtain ⟨A,he⟩ := hf.exists_finset
  exact ⟨A,h A (fun a ha => (he a).mp ha),he⟩

structure Fibre where
  f : ℝ → ℝ → ℝ
  sec : ℝ → ℝ → ℝ → ℝ
  cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2)
  smooth : Continuous (fun p : ℝ × ℝ × ℝ => sec p.1 p.2.1 p.2.2)
  diff : ∀ x y z, f x y - f x z = (y-z) * sec x y z
  bound : ∀ x (A : Finset ℝ), (∀ y ∈ A, f x y = 0) → A.card ≤ 3

namespace Fibre
variable (g : Fibre) {a b x y : ℝ}

def roots (a b x : ℝ) : Finset ℝ :=
  (bounded_set (fun y => y ∈ Set.Icc a b ∧ g.f x y = 0) 3
    (fun A h => g.bound x A fun y hy => (h y hy).2)).choose

theorem mem {t : ℝ} : t ∈ g.roots a b x ↔ t ∈ Set.Icc a b ∧ g.f x t = 0 :=
  (bounded_set (fun y => y ∈ Set.Icc a b ∧ g.f x y = 0) 3
    (fun A h => g.bound x A fun y hy => (h y hy).2)).choose_spec.2 t

theorem size (a b x) : (g.roots a b x).card ≤ 3 :=
  g.bound x _ fun _ hy => (g.mem.mp hy).2

def Simple (a b x : ℝ) := ∀ y ∈ g.roots a b x, g.sec x y y ≠ 0

private theorem persists (ha : a < y) (hb : y < b) (hz : g.f x y = 0)
    (hs : g.sec x y y ≠ 0) : ∀ᶠ u in 𝓝 x, (g.roots a b u).Nonempty := by
  have hsec : Continuous (fun t => g.sec x t y) :=
    g.smooth.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have he : ∀ᶠ t in 𝓝 y, 0 < g.sec x t y * g.sec x y y :=
    continuousAt_const.eventually_lt (hsec.mul continuous_const).continuousAt
      (mul_self_pos.mpr hs)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (he.and (Ioo_mem_nhds ha hb))
  let l := y - ε/2
  let r := y + ε/2
  have hl := hsub (show l ∈ Metric.ball y ε by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold l; constructor <;> linarith)
  have hr := hsub (show r ∈ Metric.ball y ε by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold r; constructor <;> linarith)
  have h1 : g.f x l * g.sec x y y < 0 := by
    have hd := g.diff x l y
    rw [hz,sub_zero] at hd
    rw [hd,mul_assoc]
    exact mul_neg_of_neg_of_pos (by unfold l; linarith) hl.1
  have h2 : 0 < g.f x r * g.sec x y y := by
    have hd := g.diff x r y
    rw [hz,sub_zero] at hd
    rw [hd,mul_assoc]
    exact mul_pos (by unfold r; linarith) hr.1
  have hc (z : ℝ) : Continuous (fun u => g.f u z * g.sec x y y) :=
    (g.cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have e1 := (hc l).continuousAt.eventually_lt continuousAt_const h1
  have e2 := continuousAt_const.eventually_lt (hc r).continuousAt h2
  filter_upwards [e1,e2] with u hu hv
  have cv : Continuous (fun z => g.f u z * g.sec x y y) :=
    (g.cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  obtain ⟨z,hz',e⟩ := intermediate_value_Icc (show l ≤ r by unfold l r; linarith)
    cv.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hu.le,hv.le⟩)
  exact ⟨z,g.mem.mpr ⟨⟨hl.2.1.le.trans hz'.1,hz'.2.trans hr.2.2.le⟩,
    (mul_eq_zero.mp e).resolve_right hs⟩⟩

private theorem small (hs : g.Simple a b x) (h : (g.roots a b x).card ≤ 1) :
    ∀ᶠ u in 𝓝 x, (g.roots a b u).card ≤ 1 := by
  have ev : ∀ᶠ u in 𝓝 x, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc a b,
      g.f u p.1 ≠ 0 ∨ g.f u p.2 ≠ 0 ∨ g.sec u p.1 p.2 ≠ 0 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    have c1 : Continuous (fun p : ℝ × ℝ × ℝ => g.f p.1 p.2.1) :=
      g.cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous (fun p : ℝ × ℝ × ℝ => g.f p.1 p.2.2) :=
      g.cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    by_cases ey : g.f x y = 0
    · by_cases ez : g.f x z = 0
      · have my := g.mem.mpr ⟨hy,ey⟩
        have eq : y = z := card_le_one_iff.mp h my (g.mem.mpr ⟨hz,ez⟩)
        subst z
        exact (g.smooth.continuousAt.eventually_ne (hs y my)).mono fun _ e => .inr (.inr e)
      exact (c2.continuousAt.eventually_ne ez).mono fun _ e => .inr (.inl e)
    exact (c1.continuousAt.eventually_ne ey).mono fun _ e => .inl e
  filter_upwards [ev] with u hu
  apply card_le_one_iff.mpr
  intro y z hy hz
  obtain ⟨hy,ey⟩ := g.mem.mp hy
  obtain ⟨hz,ez⟩ := g.mem.mp hz
  have hn := ((hu (y,z) ⟨hy,hz⟩).resolve_left (not_not.mpr ey)).resolve_left (not_not.mpr ez)
  have e := g.diff u y z
  rw [ey,ez,sub_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hn)

private theorem none (h : ¬ (g.roots a b x).Nonempty) :
    ∀ᶠ u in 𝓝 x, (g.roots a b u).card = 0 := by
  have ev : ∀ᶠ u in 𝓝 x, ∀ y ∈ Set.Icc a b, g.f u y ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact g.cont.continuousAt.eventually_ne fun e => h ⟨y,g.mem.mpr ⟨hy,e⟩⟩
  filter_upwards [ev] with u hu
  exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
    hu y (g.mem.mp hy).1 (g.mem.mp hy).2)

private theorem split {m : ℝ} (hl : a ≤ m) (hr : m ≤ b) (h : g.f x m ≠ 0) :
    (g.roots a b x).card = (g.roots a m x).card + (g.roots m b x).card := by
  have eq : g.roots a b x = g.roots a m x ∪ g.roots m b x := by
    ext y
    simp only [mem_union,g.mem,Set.mem_Icc]
    grind
  rw [eq]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨⟨_,e⟩,he⟩ := g.mem.mp ht
  have et := le_antisymm e (g.mem.mp hu).1.1
  exact h (et ▸ he)

theorem stable (ha : g.f x a ≠ 0) (hb : g.f x b ≠ 0) (hs : g.Simple a b x) :
    ∀ᶠ u in 𝓝 x, (g.roots a b u).card = (g.roots a b x).card := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℝ, g.f x a ≠ 0 → g.f x b ≠ 0 → g.Simple a b x →
      (g.roots a b x).card ≤ n → ∀ᶠ u in 𝓝 x, (g.roots a b u).card = (g.roots a b x).card from
    aux 3 a b ha hb hs (g.size a b x)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l r e1 e2 e3 hn
    by_cases hl : (g.roots l r x).card ≤ 1
    · by_cases hne : (g.roots l r x).Nonempty
      · obtain ⟨t,ht⟩ := hne
        obtain ⟨⟨h1,h2⟩,hz⟩ := g.mem.mp ht
        have lt : l < t := h1.lt_of_ne (fun e => e1 (e.symm ▸ hz))
        have tr : t < r := h2.lt_of_ne (fun e => e2 (e ▸ hz))
        filter_upwards [g.small e3 hl,g.persists lt tr hz (e3 _ ht)] with u hu hu'
        exact le_antisymm (hu.trans (card_pos.mpr ⟨t,ht⟩)) (hl.trans (card_pos.mpr hu'))
      · have h0 := g.none hne
        have hn0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
        exact h0.mono fun _ e => e.trans hn0.symm
    obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp (lt_of_not_ge hl)
    have pair : ∃ y ∈ g.roots l r x, ∃ z ∈ g.roots l r x, y < z := by
      rcases hne.lt_or_gt with h|h
      · exact ⟨y,hy,z,hz,h⟩
      · exact ⟨z,hz,y,hy,h⟩
    obtain ⟨s,h1,t,h2,hst⟩ := pair
    obtain ⟨m,⟨hsm,hmt⟩,hm⟩ := (Set.Ioo_infinite hst).exists_notMem_finset (g.roots l r x)
    obtain ⟨⟨hls,_⟩,hs'⟩ := g.mem.mp h1
    obtain ⟨⟨_,htr⟩,ht'⟩ := g.mem.mp h2
    have lm := hls.trans hsm.le
    have mr := hmt.le.trans htr
    have em : g.f x m ≠ 0 := fun e => hm (g.mem.mpr ⟨⟨lm,mr⟩,e⟩)
    have eq := g.split lm mr em
    have a1 := card_pos.mpr (show (g.roots l m x).Nonempty from
      ⟨s,g.mem.mpr ⟨⟨hls,hsm.le⟩,hs'⟩⟩)
    have a2 := card_pos.mpr (show (g.roots m r x).Nonempty from
      ⟨t,g.mem.mpr ⟨⟨hmt.le,htr⟩,ht'⟩⟩)
    have sl : g.Simple l m x := by
      intro y h
      obtain ⟨⟨h1,h2⟩,e⟩ := g.mem.mp h
      exact e3 _ (g.mem.mpr ⟨⟨h1,h2.trans mr⟩,e⟩)
    have sr : g.Simple m r x := by
      intro y h
      obtain ⟨⟨h1,h2⟩,e⟩ := g.mem.mp h
      exact e3 _ (g.mem.mpr ⟨⟨lm.trans h1,h2⟩,e⟩)
    have ec : Continuous (fun u => g.f u m) := g.cont.comp (continuous_id.prodMk continuous_const)
    filter_upwards [ih _ (show (g.roots l m x).card < n by omega) _ _ e1 em sl le_rfl,
      ih _ (show (g.roots m r x).card < n by omega) _ _ em e2 sr le_rfl,
      ec.continuousAt.eventually_ne em] with u hu hv he
    rw [g.split lm mr he,eq,hu,hv]

#print axioms stable

end Fibre
end Orchard.RealRows.TheoremC
