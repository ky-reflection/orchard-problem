import Orchard.CubicDensity
import Orchard.CubicFinite

/-!
# The medial law on all smooth real projective points

Choose the four arguments successively, each avoiding a finite set.
The eight points then form an affine grid. Holding three arguments
fixed leaves a composition of two chord involutions on each side.
The one-variable extension theorem removes each finite exception,
including all coincidences, flexes and points at infinity.
-/

noncomputable section
open scoped Classical
open Filter

namespace Orchard.ProjectiveCubic

variable {C : Curve}

theorem finite_doubles (q : Pt C) : Set.Finite {p : Pt C | star p p = q} := by
  have ha : Set.Finite {p : Pt C | p.rep.z = 1 ∧ star p p = q} := by
    by_contra hn
    obtain ⟨S,hS,hs⟩ := (Set.not_finite.mp hn).exists_subset_card_eq 7
    have h := doubles_affine_le_six q S (fun p hp => (hS hp).1) (fun p hp => (hS hp).2)
    omega
  apply ((finite_infinity C).union ha).subset
  intro p hp
  by_cases h : p.rep.z = 1
  · exact Or.inr ⟨h,hp⟩
  · exact Or.inl h

private theorem fresh (L : List (Pt C)) :
    ∀ᶠ p in cofinite, p ∉ L ∧ p.rep.z = 1 := by
  filter_upwards [L.toFinset.eventually_cofinite_notMem,
    (finite_infinity C).eventually_cofinite_notMem] with p hp hn
  exact ⟨fun h => hp (List.mem_toFinset.mpr h), by_contra fun h => hn h⟩

private theorem fresh_pair (p : Pt C) (L : List (Pt C)) :
    ∀ᶠ q in cofinite, (q ∉ L ∧ q.rep.z = 1) ∧ (star p q ∉ L ∧ (star p q).rep.z = 1) ∧
      star p q ≠ q := by
  filter_upwards [fresh L,(star_injective p).tendsto_cofinite.eventually (fresh L),
    (finite_doubles p).eventually_cofinite_notMem] with q hq hu hd
  refine ⟨hq,hu,?_⟩
  intro h
  apply hd
  exact (congrArg (star q) (h.symm.trans (star_comm p q))).trans (star_star q p)

/-- The order of the cofinite quantifiers matters. The fourth argument
    avoids coincidences with the first three and their chosen completions. -/
theorem generic_medial (C : Curve) :
    ∀ᶠ p : Pt C in cofinite, ∀ᶠ q in cofinite, ∀ᶠ r in cofinite, ∀ᶠ s in cofinite,
      star (star p q) (star r s) = star (star p r) (star q s) := by
  filter_upwards [fresh (C := C) []] with p hp
  filter_upwards [fresh_pair p [p]] with q hq
  filter_upwards [fresh_pair p [p,q,star p q]] with r hr
  filter_upwards [fresh_pair r [p,q,r,star p q,star p r],
    fresh_pair q [p,q,r,star p q,star p r]] with s hs hs'
  have hqr : q ≠ r := by
    intro he
    exact hr.1.1 (by simp [he])
  have hlast : star r s ≠ star q s := by
    rw [star_comm r s, star_comm q s]
    exact (star_injective s).ne hqr.symm
  apply star_medial_of_grid
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
      at hq hr hs hs' ⊢
    grind
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil] at ht
    grind

private theorem two_arguments (p q : Pt C)
    (h : ∀ᶠ r in cofinite, ∀ᶠ s in cofinite,
      star (star p q) (star r s) = star (star p r) (star q s)) (r s : Pt C) :
    star (star p q) (star r s) = star (star p r) (star q s) := by
  have hh : ∀ᶠ t in cofinite, star (star p q) (star s t) = star (star q s) (star p t) := by
    filter_upwards [h] with t ht
    rw [star_comm s t,star_comm (star q s) (star p t)]
    exact extend_chords (star p q) t (star p t) q ht s
  rw [star_comm r s,star_comm (star p r) (star q s)]
  exact extend_chords (star p q) s (star q s) p hh r

private theorem three_arguments (p : Pt C)
    (h : ∀ᶠ q in cofinite, ∀ᶠ r in cofinite, ∀ᶠ s in cofinite,
      star (star p q) (star r s) = star (star p r) (star q s)) (q r s : Pt C) :
    star (star p q) (star r s) = star (star p r) (star q s) := by
  have hh : ∀ᶠ t in cofinite, star (star r s) (star p t) = star (star p r) (star s t) := by
    filter_upwards [h] with t ht
    rw [star_comm (star r s) (star p t),star_comm s t]
    exact two_arguments p t ht r s
  rw [star_comm (star p q) (star r s),star_comm q s]
  exact extend_chords (star r s) p (star p r) s hh q

theorem star_medial (p q r s : Pt C) :
    star (star p q) (star r s) = star (star p r) (star q s) := by
  have hh : ∀ᶠ t in cofinite, star (star r s) (star q t) = star (star q s) (star r t) := by
    filter_upwards [generic_medial C] with t ht
    rw [star_comm (star r s) (star q t),star_comm (star q s) (star r t),
      star_comm q t,star_comm r t]
    exact three_arguments t ht q r s
  rw [star_comm (star p q) (star r s),star_comm (star p r) (star q s),
    star_comm p q,star_comm p r]
  exact extend_chords (star r s) q (star q s) r hh p

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.finite_doubles
#print axioms Orchard.ProjectiveCubic.generic_medial
#print axioms Orchard.ProjectiveCubic.star_medial
