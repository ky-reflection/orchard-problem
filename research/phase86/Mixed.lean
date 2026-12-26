import research.phase86.GPReady
import research.phase86.PoleStepShared
import research.phase86.PoleStepAxes

/- The residual line-plus-conic case. All the slots shared with the
transverse strip lie on the old conic, but its pivot is off that conic. -/
namespace OrchardAudit86.Weave
open Finset Orchard Orchard.Dual Orchard.RealRows Orchard.ProjectiveCubic
open Orchard.RealRows.TheoremC (Support)
open GP.Arc (Clear Ready)
open scoped Classical
noncomputable section
variable {S : Finset Point} {p q : Point} {d : Run} {l : Set Point}
    {h u : ℕ} {F : Quad}

theorem dichotomy (v : d.Valid S p) (c : Clear S d) :
    TwoLines d.partners ∨ ∃ F : Quad, F.LineFree ∧ F.On p ∧ ∃ l, IsLine l ∧
      5 ≤ (pointsOn S l).card ∧ (∀ q ∈ d.partners, q ∈ l ∨ F.On q) ∧
      ∀ i < d.m, d.q i ∈ l ∨ d.r i ∈ l := by
  rcases v.path.classify with ⟨A,b,f⟩|t|⟨Q,f,_,_,s⟩|⟨Q,f,e,L,hL,n,t,w⟩
  · exfalso
    apply c _ (Or.inl ⟨⟨A,b.1,f⟩,rfl⟩)
    intro r hr
    exact mem_zeroSet.mpr ⟨(mem_erase.mp (v.path.subset hr)).2,b.2.2 _ hr⟩
  · exact .inl t
  · exact (c _ (Or.inr ⟨Q,f,rfl⟩) s).elim
  exact .inr ⟨Q,f,e,L,hL,n,t,fun i hi =>
    w _ (Run.q_mem hi) _ (Run.r_mem hi) (v.central i hi)⟩

theorem short_overlap (v : d.Valid S p) (c : Clear S d) (f : F.LineFree)
    (e : ¬ F.On p) (A : Finset Point) (s : A ⊆ d.partners) (a : ∀ r ∈ A, F.On r) :
    A.card ≤ 6 := by
  rcases dichotomy v c with ⟨l,m,hl,hm,t⟩|⟨Q,g,w,l,hl,_,t,_⟩
  · exact (f.two_lines hl hm a (fun r hr => t r (s hr))).trans (by decide)
  exact f.line_and_conic g hl ⟨p,fun h => e (h.mp w)⟩ a (fun r hr => t r (s hr))

theorem line_side (v : d.Valid S p) (hl : IsLine l) (n : 5 ≤ (pointsOn S l).card)
    (w : ∀ i < d.m, d.q i ∈ l ∨ d.r i ∈ l) (start : d.q 0 ∈ l)
    (i : ℕ) (hi : i < d.m) : d.q i ∈ l := by
  induction i with
  | zero => exact start
  | succ i ih =>
    exact (w _ hi).resolve_right
      ((v.minus i hi).swap_last.swap.swap_last.avoids hl (by omega) (ih (by omega)))

theorem not_mixed (hs : Spans S) (hh : 3 ≤ h) (D : Arm S p q (h+1))
    (f : F.LineFree) (e : F.On p) (hl : IsLine l) (n : 5 ≤ (pointsOn S l).card)
    (t : ∀ x ∈ D.d.partners, x ∈ l ∨ F.On x)
    (w : ∀ i < D.d.m, D.d.q i ∈ l ∨ D.d.r i ∈ l) (start : D.d.q 0 ∈ l)
    (rows : ∀ i, Within h i → ∃ W : Arm S (D.Q i) p h, Clear S W.d) : False := by
  choose W good using rows
  have vf (i) (hi : Within h i) : F.On (D.R i) := by
    have b := D.bound (i := i) (by unfold Within at *;omega)
    exact (t _ (Run.r_mem b)).resolve_left
      ((D.inside.valid.central _ b).swap.swap_last.avoids hl (by omega)
        (line_side D.inside.valid hl n w start _ b))
  have off : ¬F.On (D.Q 0) :=
    fun a => f.regular (D.reg (zeroWithin _)) e a (vf _ (zeroWithin h))
  let J := Icc (-(h:ℤ)) (h:ℤ)
  let A := J.image D.R
  have sub : A ⊆ (W 0 (zeroWithin h)).d.partners := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_inter.mp (shared_slots hs W i (mem_Icc.mp hi))).2
  have small := short_overlap (W 0 (zeroWithin h)).inside.valid (good _ _) f off A sub (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact vf i (mem_Icc.mp hi))
  have inj : Set.InjOn D.R ↑J := by
    intro i hi j hj he
    have x := mem_Icc.mp hi
    have y := mem_Icc.mp hj
    exact by_contra fun ne => D.other_distinct (i := i) (k := j) (by omega) (by omega) ne he
  unfold A J at small
  rw [card_image_iff.mpr inj,Int.card_Icc] at small
  omega

#print axioms dichotomy
#print axioms short_overlap
#print axioms not_mixed
end
end OrchardAudit86.Weave
