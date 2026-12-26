import research.phase86.FiberWidth
noncomputable section
namespace OrchardAudit86.Sweep.Lines
open Finset Orchard GP PoleStep
open scoped Classical
variable {A : Type} (s : Lines A)

def Fan (p : A) (x u : Point) : Prop :=
  ∃ q ∈ s.fiber p x, ∃ l ∈ s.fiber p u, ∃ r ∈ s.fiber p u,
    Neighbors (s.allAngles q) x.1 (s.angle q l) ∧
    Neighbors (s.allAngles q) x.1 (s.angle q r) ∧ s.angle q l ≠ s.angle q r ∧
    ∀ a ∈ s.labels, a ≠ q → (s.angle q a = s.angle q l ∨ s.angle q a = s.angle q r) →
      a ∈ s.fiber p u ∨ ∃ t : Point, p ∈ s.hits t.1 t.2 ∧ a ∈ s.fiber p t ∧
        (s.hits t.1 t.2).card = 3

variable {s} {p a q : A} {x u v : Point}

theorem fiber_unique (pu : p ∈ s.hits u.1 u.2) (pv : p ∈ s.hits v.1 v.2)
    (au : a ∈ s.fiber p u) (av : a ∈ s.fiber p v) : u = v := by
  have e := (s.through pu au).2.2.symm.trans (s.through pv av).2.2
  have f := (mem_filter.mp pu).2
  rw [e] at f
  exact Prod.ext e (f.symm.trans (mem_filter.mp pv).2)

theorem fiber_sep (pu : p ∈ s.hits u.1 u.2) (px : p ∈ s.hits x.1 x.2)
    (hu : 4 ≤ (s.hits u.1 u.2).card) (hx : (s.hits x.1 x.2).card = 3) :
    u.1 ≠ x.1 := by
  intro e
  have f := (mem_filter.mp pu).2
  rw [e] at f
  have z := f.symm.trans (mem_filter.mp px).2
  rw [e,z,hx] at hu
  omega

theorem fiber_slope (inj : Set.InjOn s.m ↑s.labels) (pu : p ∈ s.hits u.1 u.2)
    (px : p ∈ s.hits x.1 x.2) (hu : 4 ≤ (s.hits u.1 u.2).card)
    (hx : (s.hits x.1 x.2).card = 3) (au : a ∈ s.fiber p u) (qx : q ∈ s.fiber p x) :
    s.m a ≠ s.m q := by
  intro he
  have e := inj (mem_filter.mp (mem_erase.mp au).2).1 (mem_filter.mp (mem_erase.mp qx).2).1 he
  subst q
  exact fiber_sep pu px hu hx (congrArg Prod.fst (fiber_unique pu px au qx))

theorem width_lt (inj : Set.InjOn s.m ↑s.labels) (pu : p ∈ s.hits u.1 u.2)
    (pv : p ∈ s.hits v.1 v.2) (px : p ∈ s.hits x.1 x.2)
    (hu : 4 ≤ (s.hits u.1 u.2).card) (hv : 4 ≤ (s.hits v.1 v.2).card)
    (hx : (s.hits x.1 x.2).card = 3) (uv : u ≠ v) (f : s.Fan p x u)
    {L R a b : A} (maxU : ∀ i ∈ s.fiber p u, ∀ j ∈ s.fiber p u,
     |s.height p i - s.height p j| ≤ |s.height p L - s.height p R|)
    (ha : a ∈ s.fiber p v) (hb : b ∈ s.fiber p v) :
    |s.height p a - s.height p b| * |u.1-x.1| <
      |s.height p L - s.height p R| * |v.1-x.1| := by
  obtain ⟨q,hq,l,hl,r,hr,e,g,ne,c⟩ := f
  have U := fiber_sep pu px hu hx
  have V := fiber_sep pv px hv hx
  have sr := fun i (hi : i ∈ s.fiber p u) => fiber_slope inj pu px hu hx hi hq
  have sv := fun i (hi : i ∈ s.fiber p v) => fiber_slope inj pv px hv hx hi hq
  have inside (i : A) (hi : i ∈ s.fiber p v) :
      s.angle q i ∈ s.allAngles q ∧ s.angle q i ≠ x.1 ∧
      s.angle q i ≠ s.angle q l ∧ s.angle q i ≠ s.angle q r := by
    have m := (mem_filter.mp (mem_erase.mp hi).2).1
    have n : i ≠ q := fun d => sv i hi (congrArg _ d)
    refine ⟨mem_image_of_mem _ (mem_erase.mpr ⟨n,m⟩),
      (s.inverse px hq pv hi V (sv _ hi)).1, not_or.mp ?_⟩
    intro e'
    rcases c i m n e' with h|⟨t,pt,it,ht⟩
    · exact uv (fiber_unique pu pv h hi)
    exact fiber_sep pv pt hv ht (congrArg Prod.fst (fiber_unique pv pt hi it))
  have w := inv_strict e g ne (inside a ha) (inside b hb)
  have d := s.distance px hq pu hl hr U (sr _ hl) (sr _ hr)
  have d' := s.distance px hq pv ha hb V (sv _ ha) (sv _ hb)
  have t := abs_pos.mpr (sub_ne_zero.mpr (s.through px hq).1)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (maxU _ hl _ hr) (abs_nonneg _))
  apply lt_of_mul_lt_mul_right _ t.le
  rw [mul_right_comm _ |u.1-x.1|,mul_right_comm _ |v.1-x.1|,d,d']
  rw [mul_right_comm _ |v.1-x.1|]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right w (abs_pos.mpr (sub_ne_zero.mpr U)))
    (abs_pos.mpr (sub_ne_zero.mpr V))

#print axioms width_lt
end OrchardAudit86.Sweep.Lines
