import research.translation.ChartAutomorphism
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open Set Topology
variable {x : ℝ → Pt K} {a b t : ℝ}

theorem unit_generic (h : UnitPath x 0 b) (pos : 0 < b) :
    Tendsto x (𝓝[>] 0) cofinite := by
  obtain ⟨f⟩ := frame_nonempty (x 0)
  have hx := h.cont 0 (left_mem_Icc.mpr pos.le)
  have H := inter_mem (self_mem_nhdsWithin (s := Icc (0:ℝ) b))
    (inter_mem (f.den_eventually hx) (f.flux_eventually hx))
  rw [nhdsWithin_Icc_eq_nhdsGE pos] at H
  obtain ⟨t,ht,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp H
  have htb := (hs (right_mem_Icc.mpr ht.le)).1.2
  have mono := ((h.restrict le_rfl htb).chart f (fun _ hz => (hs hz).2)).strict
  apply le_cofinite_iff_eventually_ne.mpr
  intro y
  rw [eventually_map]
  by_cases ne : x 0 = y
  · subst y
    filter_upwards [Ioc_mem_nhdsGT ht] with u hu
    have cmp := mono (left_mem_Icc.mpr ht.le) (Ioc_subset_Icc_self hu) hu.1
    exact fun e => cmp.ne (congrArg (fun z : Pt K => f.level z.rep) e.symm)
  have hy : PointLimit (fun _ : ℝ => y) (𝓝[Icc (0:ℝ) b] 0) y :=
    ⟨_,approaches_const y.rep,Eventually.of_forall fun _ => represents_self _⟩
  exact (hx.separate hy ne).filter_mono
    (by rw [nhdsWithin_Icc_eq_nhdsGE pos]; exact nhdsWithin_mono _ Ioi_subset_Ici_self)

def trail (x : ℝ → Pt K) (t : ℝ) (s : ℝ) := x (t+s)

theorem trail_generic (h : UnitPath x a b) (ht : t ∈ Ico a b) :
    Tendsto (trail x t) (𝓝[>] 0) cofinite :=
  unit_generic (h.restrict ht.1 le_rfl).shift (sub_pos.mpr ht.2)

theorem trail_translate (h : UnitPath x a b) (ha : a < b) (ht : t ∈ Ico a b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), plus (x a) (trail x a s) (x t) = trail x t s := by
  have first := h.shift.translate (x a) (x t)
  have second := (h.restrict ht.1 le_rfl).shift
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ha),Ioc_mem_nhdsGT (sub_pos.mpr ht.2)] with s l r
  exact (first.restrict le_rfl l.2).end_eq (second.restrict le_rfl r.2) l.1.le
    (by change plus _ (x (a+0)) _ = x (t+0); rw [add_zero,add_zero,zero_plus])

abbrev RightRing := Germ (𝓝[>] (0:ℝ)) ℝ

def coeffAt (p : PencilAxes K) (h : UnitPath x a b) (ht : t ∈ Ico a b) :
    p.profile.FunctionField →+* RightRing := (pull (trail_generic h ht)).comp p.realize

theorem coeff_shift (p : PencilAxes K) (h : UnitPath x a b) (ha : a < b) (ht : t ∈ Ico a b)
    (z : p.profile.FunctionField) :
    p.coeffAt h (left_mem_Ico.mpr ha) (p.move (x a) (x t) z) = p.coeffAt h ht z := by
  obtain ⟨f,hf⟩ : ∃ f : Pt K → ℝ, p.realize z = (f : LocalRing K) :=
    Germ.inductionOn (p.realize z) fun f => ⟨f,rfl⟩
  rw [coeffAt,coeffAt,RingHom.comp_apply,RingHom.comp_apply,p.move_spec _ _ _ hf,hf]
  apply Germ.coe_eq.mpr
  exact (trail_translate h ha ht).mono fun _ u => congrArg f u

def readAt (p : PencilAxes K) (h : UnitPath x a b) (ht : t ∈ Ico a b) :
    (p.profile.FunctionField)[X] →+* RightRing :=
  eval₂RingHom (p.coeffAt h ht) (fun s : ℝ => t+s)

theorem read_scalar (p : PencilAxes K) (h : UnitPath x a b) (ht : t ∈ Ico a b) (c : ℝ) :
    p.coeffAt h ht (p.scalar c) = ((fun _ : ℝ => c) : RightRing) := by
  rw [coeffAt,RingHom.comp_apply,scalar_spec]
  rfl

end Orchard.ProjectiveCubic.PencilAxes
