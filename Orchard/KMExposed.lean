import Orchard.KMGeometry

/-!
# Exposed elements of a finite real planar set

A large multiple of any given objective, perturbed by a separating
projection, exposes a single maximizer. This avoids assumptions about
strict convexity, general position or the number of tied extrema.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def Supports (D : Finset Point) (d v : Point) : Prop :=
  ∀ e ∈ D, e ≠ d → dot e v < dot d v

def vertices (D : Finset Point) : Finset Point := D.filter fun d => ∃ v, Supports D d v

variable {D : Finset Point} {a b d : Point}

theorem mem_vertices : d ∈ vertices D ↔ d ∈ D ∧ ∃ v, Supports D d v := mem_filter

theorem exposed_max (h : D.Nonempty) (u : Point) :
    ∃ d ∈ vertices D, ∀ e ∈ D, dot e u ≤ dot d u := by
  obtain ⟨t, ht⟩ := Projection.separating D
  obtain ⟨m, hm, hmax⟩ := D.exists_max_image (fun e => dot e u) h
  let F := D.filter fun e => dot e u = dot m u
  have hf : F.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨d, hd, hsep⟩ := F.exists_max_image (Projection.coord t) hf
  obtain ⟨hd, heq⟩ := mem_filter.mp hd
  have htop (e : Point) (he : e ∈ D) : dot e u ≤ dot d u := heq.symm ▸ hmax e he
  let ratio := fun e => (Projection.coord t e - Projection.coord t d) / (dot d u - dot e u)
  obtain ⟨z, _, hz⟩ := D.exists_max_image ratio h
  let c := ratio z + 1
  refine ⟨d, mem_vertices.mpr ⟨hd, (c*u.1 + 1, c*u.2 + t), ?_⟩, htop⟩
  intro e he hne
  have step : Projection.coord t e - Projection.coord t d < c * (dot d u - dot e u) := by
    rcases (htop e he).eq_or_lt with heq' | hlt
    · have h₁ := hsep e (mem_filter.mpr ⟨he, heq'.trans heq⟩)
      have h₂ := lt_of_le_of_ne h₁ (fun eq => hne (ht he hd eq))
      rw [heq', sub_self, mul_zero]
      exact sub_neg.mpr h₂
    · have hlt' : ratio e < c := lt_of_le_of_lt (hz e he) (lt_add_one _)
      exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp hlt'
  simp only [dot, Projection.coord] at step ⊢
  linarith

theorem exposed_min (h : D.Nonempty) (u : Point) :
    ∃ d ∈ vertices D, ∀ e ∈ D, dot d u ≤ dot e u := by
  obtain ⟨d, hd, h'⟩ := exposed_max h (-u.1, -u.2)
  refine ⟨d, hd, ?_⟩
  intro e he
  have := h' e he
  simp only [dot] at this ⊢
  linarith

theorem exposed_pair {u : Point} (ha : a ∈ D) (hb : b ∈ D)
    (h : dot a u ≠ dot b u) :
    ∃ d ∈ vertices D, ∃ e ∈ vertices D, dot d u < dot e u := by
  obtain ⟨d, hd, h₁⟩ := exposed_min ⟨a, ha⟩ u
  obtain ⟨e, he, h₂⟩ := exposed_max ⟨a, ha⟩ u
  refine ⟨d, hd, e, he, ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact lt_of_le_of_lt (h₁ _ ha) (lt_of_lt_of_le h (h₂ _ hb))
  · exact lt_of_le_of_lt (h₁ _ hb) (lt_of_lt_of_le h (h₂ _ ha))

theorem two_vertices (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b) :
    2 ≤ (vertices D).card := by
  obtain ⟨t, ht⟩ := Projection.separating D
  have h : dot a (1, t) ≠ dot b (1, t) := by
    intro he
    apply hne
    apply ht ha hb
    simpa [dot, Projection.coord, mul_comm] using he
  obtain ⟨d, hd, e, he, hlt⟩ := exposed_pair ha hb h
  exact one_lt_card.mpr ⟨d, hd, e, he, fun hde => hlt.ne (hde ▸ rfl)⟩

theorem three_vertices
    (h : ∀ u : Point, u ≠ (0,0) → ∃ a ∈ D, ∃ b ∈ D, dot a u ≠ dot b u) :
    3 ≤ (vertices D).card := by
  obtain ⟨a, ha, b, hb, hne⟩ := h (1, 0) (by simp)
  obtain ⟨d, hd, e, he, hde⟩ := one_lt_card.mp
    (two_vertices ha hb (fun h => hne (h ▸ rfl)))
  let u := (d.2 - e.2, e.1 - d.1)
  have hu : u ≠ (0,0) := by
    intro eq
    have h₁ : d.2 - e.2 = 0 := congrArg Prod.fst eq
    have h₂ : e.1 - d.1 = 0 := congrArg Prod.snd eq
    exact hde (Prod.ext (sub_eq_zero.mp h₂).symm (sub_eq_zero.mp h₁))
  have heq : dot d u = dot e u := by simp only [dot, u]; ring
  obtain ⟨a', ha', b', hb', hne'⟩ := h u hu
  obtain ⟨d', hd', e', he', hlt⟩ := exposed_pair ha' hb' hne'
  have hthird (z : Point) (hz : z ∈ vertices D) (hne : dot z u ≠ dot d u) :
      3 ≤ (vertices D).card :=
    two_lt_card.mpr ⟨d, hd, e, he, z, hz, hde,
      fun h => hne (h.symm ▸ rfl), fun h => hne (by rw [← h, heq])⟩
  by_cases eq : dot d' u = dot d u
  · exact hthird _ he' (fun h => hlt.ne (eq.trans h.symm))
  · exact hthird _ hd' eq

end Orchard.KM

#print axioms Orchard.KM.exposed_max
#print axioms Orchard.KM.two_vertices
#print axioms Orchard.KM.three_vertices
