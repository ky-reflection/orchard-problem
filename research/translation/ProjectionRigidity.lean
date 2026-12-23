import research.translation.ArcRigidity
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open RealRows.TheoremC.Spectrum.Elim
open Set Topology
variable {x : ℝ → Pt K} {a b : ℝ} {B : Finset (Pt K)} {A : Bi} {u v w : ℝ → ℝ}

/-- The actual signed primitives exist at both extreme roots, including
continuous extensions to the two end directions. -/
theorem Joined.coordinates_exist (j : p.Joined B a b) (cl : GridClosed B) :
    ∃ u v : ℝ → ℝ, ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (p.motion p.profile.lower t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t) := by
  obtain ⟨_,_,_,_,l⟩ := j.lower.lift cl j.left j.right j.lt
  obtain ⟨_,_,_,_,r⟩ := j.upper.lift cl j.left j.right j.lt
  obtain ⟨u,c,d⟩ := l.primitive j.lt j.lower.motion_cont (fun t ht => p.speed_ne (j.lower.simple t ht))
  obtain ⟨v,e,f⟩ := r.primitive j.lt j.upper.motion_cont (fun t ht => p.speed_ne (j.upper.simple t ht))
  exact ⟨u,v,c,e,d,f⟩

theorem Joined.law (j : p.Joined B a b)
    (coord : ∀ t ∈ Icc a b, Represents (x t) (p.loc t (p.profile.lower t)))
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t) :
    ∀ t ∈ Ioo a b, p.profileLaw x v (p.motion p.profile.lower) t := by
  intro t ht
  have three := j.three t ht
  obtain ⟨_,rate,_⟩ := p.branch_relations three
  have d := sub_pos.mpr three.yz
  have c := sub_pos.mpr three.xy
  let r := (p.profile.middle t-p.profile.lower t)/(p.profile.upper t-p.profile.middle t)
  have rel : p.motion p.profile.upper t = r * p.motion p.profile.lower t := by
    unfold r motion
    rw [div_mul_eq_mul_div,eq_div_iff d.ne',mul_comm]
    exact rate.symm
  have pos := div_pos c d
  unfold profileLaw
  rw [(p.coordinates (coord t (Ioo_subset_Icc_self ht))).2.1]
  refine ⟨(j.visible _ (Ioo_subset_Icc_self ht)).1.ne',r,pos,rel ▸ dv t ht,?_⟩
  exact three.hit one_pos pos (by rw [one_mul,div_mul_cancel₀ _ d.ne'])

theorem Joined.rigidity (j : p.Joined B a b) (cl : GridClosed B)
    (uc : ContinuousOn u (Icc a b))
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (p.motion p.profile.lower t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t)
    (fit : Fits 4 A) (ne : A ≠ 0)
    (eq : ∀ t ∈ Ioo a b, MvPolynomial.eval (xy (u t) (v t)) A = 0)
    (s : Finset ℝ) (inside : ∀ t ∈ s, t ∈ Ioo a b)
    (marks : ∀ t ∈ s, p.Marked B t) : s.card ≤ 768 := by
  obtain ⟨x,_,_,coord,arc⟩ := j.lower.lift cl j.left j.right j.lt
  refine p.oriented_bound arc uc du j.lower.motion_cont
    (fun t ht => p.speed_ne (j.lower.simple t ht)) j.lt (j.law coord dv) ?_
    cl s inside ?_ fit ne eq
  · exact continuousOn_id.congr fun t ht =>
      (p.coordinates (coord t (Ioo_subset_Icc_self ht))).2.1
  intro t ht
  have m := Ioo_subset_Icc_self (inside t ht)
  obtain ⟨q,hq,e⟩ := (marks _ ht).site cl (j.lower.zero _ m)
  rwa [(coord t m).unique e]

/-- A whole open regular interval, without assuming marked endpoints.
The finite set counts actual marked directions, not parameter samples. -/
theorem projection_rigidity (p : PencilAxes K) (cl : GridClosed B)
    (regular : ∀ t ∈ Ioo a b, 0 < p.profile.discr.eval t)
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (p.motion p.profile.lower t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t)
    (fit : Fits 4 A) (ne : A ≠ 0)
    (eq : ∀ t ∈ Ioo a b, MvPolynomial.eval (xy (u t) (v t)) A = 0)
    (s : Finset ℝ) (inside : ∀ t ∈ s, t ∈ Ioo a b)
    (marks : ∀ t ∈ s, p.Marked B t) : s.card ≤ 770 := by
  by_contra! h
  have big : 1 < s.card := by omega
  have m := Finset.card_pos.mp (show 0 < s.card by omega)
  let l := s.min' m
  let r := s.max' m
  have L : l ∈ s := s.min'_mem _
  have R : r ∈ s := s.max'_mem _
  have lt : l < r := by
    obtain ⟨x,hx,y,hy,d⟩ := Finset.one_lt_card.mp big
    rcases d.lt_or_gt with a|a
    · exact (s.min'_le x hx).trans_lt (a.trans_le (s.le_max' y hy))
    exact (s.min'_le y hy).trans_lt (a.trans_le (s.le_max' x hx))
  have sub := Icc_subset_Ioo (inside _ L).1 (inside _ R).2
  have rest := Ioo_subset_Icc_self.trans sub
  have j : p.Joined B l r := ⟨lt,marks _ L,marks _ R,fun t ht => regular _ (rest ht)⟩
  let T := (s.erase l).erase r
  have k : T.card ≤ 768 := by
    apply j.rigidity cl (u := u) (v := v)
      (fun t ht => (du t (sub ht)).continuousAt.continuousWithinAt) (fun t ht => du _ (rest ht))
      (fun t ht => dv _ (rest ht)) fit ne (fun t ht => eq _ (rest ht))
    · intro t ht
      obtain ⟨nr,e⟩ := Finset.mem_erase.mp ht
      obtain ⟨nl,f⟩ := Finset.mem_erase.mp e
      exact ⟨(s.min'_le t f).lt_of_ne nl.symm,(s.le_max' t f).lt_of_ne nr⟩
    exact fun t ht => marks t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
  have z := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨lt.ne',R⟩)
  have := Finset.card_erase_add_one L
  unfold T at k
  omega

#print axioms projection_rigidity

end Orchard.ProjectiveCubic.PencilAxes
