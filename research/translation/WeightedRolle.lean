import research.translation.CutCells
import research.translation.RootFraction
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

variable {U : Set ℝ} {f : ℝ → ℝ}

def Rigid (J : Set ℝ) (f : ℝ → ℝ) :=
  (∀ x ∈ J, f x = 0) ∨ {x ∈ J | f x = 0}.Subsingleton

theorem refine_cuts (o : IsOpen U) (ord : U.OrdConnected) (s : Finset ℝ)
    (h : ∀ a b, Set.Ioo a b ⊆ U → Clear (Ioo a b) s → Rigid (Ioo a b) f) :
    ∃ t : Finset ℝ, t.card ≤ 3*s.card+1 ∧ Cuts U f t := by
  let E := {x ∈ U | f x = 0 ∧ ¬∀ᶠ y in 𝓝 x, f y = 0}
  have size (t : Finset ℝ) (sub : ↑t ⊆ E) : t.card ≤ 2*s.card+1 := by
    rw [show 2*s.card+1 = s.card + (s.card+1)*1 by omega]
    apply partition_bound o ord (fun x hx => (sub hx).1)
    intro a b u c F sf loc
    rcases h a b u c with z | z
    · have empty : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        (sub (sf hx)).2.2 (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (loc _ hx)) z)
      simp [empty]
    exact Finset.card_le_one.mpr fun x hx y hy =>
      z ⟨loc _ hx,(sub (sf hx)).2.1⟩ ⟨loc _ hy,(sub (sf hy)).2.1⟩
  have fin : E.Finite := by
    by_contra inf
    obtain ⟨t,sub,m⟩ := (Set.not_finite.mp inf).exists_subset_card_eq (2*s.card+2)
    have := size t sub
    omega
  refine ⟨s ∪ fin.toFinset,(Finset.card_union_le _ _).trans ?_,?_⟩
  · have := size fin.toFinset (by simp)
    omega
  intro a b u c
  rcases h a b u (c.mono Finset.subset_union_left) with z|z
  · exact .inl z
  right
  intro x hx e
  have ev : ∀ᶠ y in 𝓝 x, f y = 0 := by
    by_contra n
    exact c x hx (mem_union.mpr (.inr (fin.mem_toFinset.mpr ⟨u hx,e,n⟩)))
  obtain ⟨y,⟨hy,me⟩,ne⟩ := (((ev.and (eventually_mem_set.mpr
    (isOpen_Ioo.mem_nhds hx))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi x))).and
    self_mem_nhdsWithin).exists
  exact (show x < y from ne).ne (z ⟨hx,e⟩ ⟨me,hy⟩)

theorem quotient_rigid {a b : ℝ} {r d : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, HasDerivAt r (d t) t)
    (k : Stable (Ioo a b) d) : Rigid (Ioo a b) r := by
  have mean (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (l : x < y) :
      ∃ t ∈ Ioo a b, d t = (r y-r x)/(y-x) := by
    have u := Icc_subset_Ioo hx.1 hy.2
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope r d l
      (fun t m => (h t (u m)).continuousAt.continuousWithinAt)
      (fun t m => h t (u (Ioo_subset_Icc_self m)))
    exact ⟨t,u (Ioo_subset_Icc_self ht),e⟩
  rcases k with z|z
  · have eq (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (l : x < y) : r y = r x := by
      obtain ⟨t,u,e⟩ := mean x y hx hy l
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (e.symm.trans (z _ u))).resolve_right
        (sub_ne_zero.mpr l.ne'))
    by_cases n : ∃ x ∈ Ioo a b, r x = 0
    · obtain ⟨x,hx,e⟩ := n
      left
      intro y hy
      rcases lt_trichotomy x y with l|l|l
      · exact (eq _ _ hx hy l).trans e
      · exact l ▸ e
      exact (eq _ _ hy hx l).symm.trans e
    exact .inr (fun x hx => (n ⟨x,hx⟩).elim)
  right
  rintro x ⟨hx,e⟩ y ⟨hy,f⟩
  by_contra ne
  wlog l : x < y generalizing x y
  · exact this hy f hx e (Ne.symm ne) (lt_of_le_of_ne (not_lt.mp l) (Ne.symm ne))
  obtain ⟨t,m,k⟩ := mean _ _ hx hy l
  exact z _ m (by rw [k,e,f,sub_zero,zero_div])

namespace Family
variable {ι : Type} {W : Family ι} {f : Fn ι}

variable {q dq df G r : Fn ι}

theorem weighted (a : W.Split q) (b : W.Split G) (c : W.Split r)
    (u : W.D q dq) (v : W.D f df) (e : G = q*df-dq*f)
    (low : ∀ i t, q i t = 0 → f i t = r i t) : W.Split f := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,k⟩ := b
  obtain ⟨C,l⟩ := c
  refine ⟨3*(A+B+C)+1,fun i => ?_⟩
  obtain ⟨s,hs,S⟩ := h i
  obtain ⟨t,ht,T⟩ := k i
  obtain ⟨z,hz,Z⟩ := l i
  suffices res : ∃ w : Finset ℝ, w.card ≤ 3*(s ∪ t ∪ z).card+1 ∧ Cuts (W.dom i) (f i) w by
    obtain ⟨w,p,g⟩ := res
    have := Finset.card_union_le s t
    have := Finset.card_union_le (s ∪ t) z
    exact ⟨w,by omega,g⟩
  apply refine_cuts isOpen_Ioo ordConnected_Ioo
  intro x y sub m
  have st := m.mono (show s ∪ t ⊆ s ∪ t ∪ z from Finset.subset_union_left)
  rcases S x y sub (st.mono Finset.subset_union_left) with zero|n
  · rcases Z x y sub (m.mono Finset.subset_union_right) with w|w
    · exact .inl fun a ha => (low i a (zero a ha)).trans (w _ ha)
    exact .inr fun a ha => (w _ ha.1 ((low i a (zero a ha.1)).symm.trans ha.2)).elim
  have de (a) (ha : a ∈ Ioo x y) :
      HasDerivAt (fun t => f i t / q i t) (G i a / q i a ^ 2) a := by
    rw [e]
    simpa only [Pi.sub_apply,Pi.mul_apply,mul_comm] using!
      (v i a (sub ha)).div (u i a (sub ha)) (n a ha)
  have d : Stable (Ioo x y) (fun a => G i a / q i a^2) := by
    rcases T x y sub (st.mono Finset.subset_union_right) with w|w
    · exact .inl fun a ha => by simp only [w _ ha,zero_div]
    exact .inr fun a ha => div_ne_zero (w _ ha) (pow_ne_zero _ (n _ ha))
  rcases quotient_rigid de d with w|w
  · exact .inl fun a ha => (div_eq_zero_iff.mp (w _ ha)).resolve_right (n a ha)
  exact .inr fun a ha b hb => w ⟨ha.1,by simp only [ha.2,zero_div]⟩ ⟨hb.1,by simp only [hb.2,zero_div]⟩

end Family
end Orchard.ZeroCount
