import Orchard.PencilLocal
import Orchard.PencilComparison

/-!
# Uniqueness of unit speed paths on the smooth real locus

The scalar inverse argument applies in a transverse projection
near any point at which two paths agree. The last common time in
a compact interval must therefore be the far endpoint.
-/

noncomputable section
open Set Filter Topology

namespace Orchard.ProjectiveCubic

variable {K : Curve} {x y : ℝ → Pt K} {a b c d : ℝ}

structure UnitPath (x : ℝ → Pt K) (a b : ℝ) : Prop where
  cont : ∀ t ∈ Icc a b, PointLimit x (𝓝[Icc a b] t) (x t)
  rate : ∀ t ∈ Ioo a b, CurveRate x t 1

namespace UnitPath

theorem restrict (h : UnitPath x a b) (ha : a ≤ c) (hb : d ≤ b) : UnitPath x c d :=
  ⟨fun t ht => (h.cont t (Icc_subset_Icc ha hb ht)).along
    (tendsto_id'.mpr (nhdsWithin_mono t (Icc_subset_Icc ha hb))),
   fun t ht => h.rate t (Ioo_subset_Ioo ha hb ht)⟩

theorem chart (h : UnitPath x a b) {p : Pt K} (f : Frame p)
    (hd : ∀ t ∈ Icc a b, f.den (x t).rep ≠ 0 ∧ 0 < f.flux (x t).rep) :
    PositiveMotion (fun t => f.level (x t).rep) (fun t => f.flux (x t).rep) a b := by
  refine ⟨fun t ht => f.level_limit (h.cont t ht) (hd t ht).1,?_,
    fun t ht => (hd t (Ioo_subset_Icc_self ht)).2⟩
  intro t ht
  simpa only [one_mul] using f.curve_level (h.rate t ht) (hd t (Ioo_subset_Icc_self ht)).1

theorem advance (h : UnitPath x a b) (k : UnitPath y a b)
    (hab : a < b) (he : x a = y a) : ∃ t ∈ Ioc a b, x t = y t := by
  obtain ⟨f⟩ := frame_nonempty (x a)
  have hx := h.cont a (left_mem_Icc.mpr hab.le)
  have hy := k.cont a (left_mem_Icc.mpr hab.le)
  rw [← he] at hy
  obtain ⟨u,hu,hr⟩ := f.local_rectangle hx hy
  have H := inter_mem (inter_mem hu (self_mem_nhdsWithin (s := Icc a b)))
    (inter_mem (inter_mem (f.den_eventually hx) (f.flux_eventually hx))
      (inter_mem (f.den_eventually hy) (f.flux_eventually hy)))
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at H
  obtain ⟨t,ht,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp H
  have htb := (hs (right_mem_Icc.mpr ht.le)).1.2.2
  have h₁ := (h.restrict le_rfl htb).chart f (fun _ hz => (hs hz).2.1)
  have h₂ := (k.restrict le_rfl htb).chart f (fun _ hz => (hs hz).2.2)
  have hu' := (hs (right_mem_Icc.mpr ht.le)).1.1
  refine ⟨t,⟨ht,htb⟩,hr t hu' t hu' (h₁.end_eq h₂ ht ?_ ?_)⟩
  · rw [← he]
  intro v hv w hw hvw
  rw [hr v (hs (Ioo_subset_Icc_self hv)).1.1 w (hs (Ioo_subset_Icc_self hw)).1.1 hvw]

theorem common_closed (h : UnitPath x a b) (k : UnitPath y a b) :
    IsClosed {t ∈ Icc a b | x t = y t} := by
  rw [isClosed_iff_frequently]
  intro t ht
  have hmem : t ∈ Icc a b := isClosed_iff_frequently.mp isClosed_Icc t
    (ht.mono fun _ hu => hu.1)
  refine ⟨hmem,?_⟩
  by_contra hn
  have hs := (h.cont t hmem).separate (k.cont t hmem) hn
  apply ht
  filter_upwards [eventually_nhdsWithin_iff.mp hs] with u hu
  exact fun he => hu he.1 he.2

theorem end_eq (h : UnitPath x a b) (k : UnitPath y a b)
    (hab : a ≤ b) (he : x a = y a) : x b = y b := by
  have hc := isCompact_Icc.of_isClosed_subset (h.common_closed k) (fun _ ht => ht.1)
  obtain ⟨t,⟨ht,he'⟩,hm⟩ := hc.exists_isGreatest ⟨a,left_mem_Icc.mpr hab,he⟩
  rcases ht.2.eq_or_lt with rfl | htb
  · exact he'
  obtain ⟨u,hu,hu'⟩ := (h.restrict ht.1 le_rfl).advance (k.restrict ht.1 le_rfl) htb he'
  exact False.elim (hu.1.not_ge (hm (show u ∈ {z ∈ Icc a b | x z = y z} from
    ⟨⟨ht.1.trans hu.1.le,hu.2⟩,hu'⟩)))

end UnitPath
end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.UnitPath.advance
#print axioms Orchard.ProjectiveCubic.UnitPath.end_eq
