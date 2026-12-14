import Orchard.PencilPrimitive

/-!
# Absolute increments and the sum of three arc lengths

A nonzero continuous velocity has constant sign on a gap. Its
absolute value has a primitive whose increment counts the grid
sites. The sum identity for absolute velocities then gives the
same identity for these counts.
-/

noncomputable section
open Set

namespace Orchard.ProjectiveCubic

structure ArcLength (v : ℝ → ℝ) (a b δ : ℝ) (n : ℕ) where
  F : ℝ → ℝ
  cont : ContinuousOn F (Icc a b)
  deriv : ∀ t ∈ Ioo a b, HasDerivAt F |v t| t
  increment : F b-F a = n*δ

variable {K : Curve} {x : ℝ → Pt K} {v w u : ℝ → ℝ} {a b δ : ℝ}
  {P : Finset (Pt K)} {i j k : ℕ}

theorem CubicArc.length (h : CubicArc x v a b) (hab : a < b)
    (hc : ContinuousOn v (Ioo a b)) (hn : ∀ t ∈ Ioo a b, v t ≠ 0)
    (hs : GridScale P δ) (ha : x a ∈ P) (hb : x b ∈ P) :
    Nonempty (ArcLength v a b δ ((innerSites P x a b).card+1)) := by
  obtain ⟨F,hF,hd⟩ := h.primitive hab hc hn
  by_cases hg : ∃ t ∈ Ioo a b, v t < 0
  · obtain ⟨t,ht,ht'⟩ := hg
    have hv (u) (hu : u ∈ Ioo a b) : v u < 0 := by
      by_contra! hlu
      obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value ht hu hc ⟨ht'.le,hlu⟩
      exact hn z hz he
    refine ⟨⟨-F,hF.neg,?_,?_⟩⟩
    · intro u hu
      rw [abs_of_neg (hv _ hu)]
      exact (hd u hu).neg
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,Nat.cast_add,Nat.cast_one]
    exact h.length_neg hF hd hv hab hs ha hb
  have hp (u) (hu : u ∈ Ioo a b) : 0 < v u :=
    lt_of_le_of_ne (le_of_not_gt fun he => hg ⟨u,hu,he⟩) (hn u hu).symm
  refine ⟨⟨F,hF,?_,?_⟩⟩
  · intro u hu
    rw [abs_of_pos (hp _ hu)]
    exact hd u hu
  rw [Nat.cast_add,Nat.cast_one]
  exact h.length_pos ⟨hF,hd,hp⟩ hab hs ha hb

theorem ArcLength.add (f : ArcLength v a b δ i) (g : ArcLength w a b δ j)
    (h : ArcLength u a b δ k) (hab : a < b) (hδ : 0 < δ)
    (hs : ∀ t ∈ Ioo a b, |v t|+|w t|=|u t|) : i+j=k := by
  let G := f.F+g.F-h.F
  have hd (t) (ht : t ∈ Ioo a b) : HasDerivAt G 0 t := by
    have he := ((f.deriv _ ht).add (g.deriv _ ht)).sub (h.deriv _ ht)
    rw [hs t ht,sub_self] at he
    exact he
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) hab
    ((f.cont.add g.cont).sub h.cont) hd
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at he
  simp only [G,Pi.sub_apply,Pi.add_apply] at he
  have h₁ : ((i:ℝ)+j) = k := by
    apply mul_right_cancel₀ hδ.ne'
    linarith only [he,f.increment,g.increment,h.increment]
  exact_mod_cast h₁

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.CubicArc.length
#print axioms Orchard.ProjectiveCubic.ArcLength.add
