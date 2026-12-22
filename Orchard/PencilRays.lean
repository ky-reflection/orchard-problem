import Orchard.PencilSign

/-!
# Choosing an isolated pair in a prescribed pencil

A nonisolated pivot r sends all isolated points to triple rays. Each
ray contributes at most one isolated point plus a bonus of one for
containing an isolated pair. In any two-colouring, a sufficiently
large supply of these pairs meets a sufficiently large colour class.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S : Finset Point} {r p q : Point} {l : Set Point} {m k : ℕ}

/-- The triple rays at r that contain two isolated points. -/
def pairedRays (S : Finset Point) (r : Point) :=
  (incidentLines S r 3).filter fun l => 2 ≤ (pointsOn (isolated S) l).card

theorem ray_before_erase (hr : r ∈ S) (hn : r ∉ isolated S) (hl : l ∈ incidentLines S r 3) :
    pointsOn (isolated S) l ⊆ (pointsOn S l).erase r ∧ ((pointsOn S l).erase r).card = 2 := by
  obtain ⟨⟨_,hc⟩,h⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨ha,h₁⟩ := mem_pointsOn.mp ha
    exact mem_erase.mpr ⟨fun e => hn (e ▸ ha),mem_pointsOn.mpr ⟨(mem_filter.mp ha).1,h₁⟩⟩
  rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hr,h⟩),hc]

theorem pairedRays_bound (hr : r ∈ S) (hn : r ∉ isolated S) :
    (isolated S).card ≤ (incidentLines S r 3).card + (pairedRays S r).card := by
  have hm : (↑(isolated S) : Set Point).MapsTo (line r) ↑(incidentLines S r 3) := by
    intro a ha
    have har : a ≠ r := fun e => hn (e ▸ ha)
    have hl := isolated_line ha hr har
    rw [← flipped_line har] at hl
    exact mem_filter.mpr ⟨hl,left_mem_line _ _⟩
  rw [card_eq_sum_card_fiberwise hm,pairedRays,card_eq_sum_ones (incidentLines S r 3),
    card_eq_sum_ones ((incidentLines S r 3).filter _),sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  have hs : ((isolated S).filter fun a => line r a = l) ⊆ pointsOn (isolated S) l := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_pointsOn.mpr ⟨ha,he ▸ right_mem_line _ _⟩
  obtain ⟨hs',he⟩ := ray_before_erase hr hn hl
  have := card_le_card hs
  have := card_le_card hs'
  split <;> omega

def RayRepresentatives (S : Finset Point) (r : Point) (f : Set Point → Point) : Prop :=
  ∀ l ∈ incidentLines S r 3, f l ∈ S ∧ r ≠ f l ∧ line r (f l) = l

theorem ray_representatives (hr : r ∈ S) : ∃ f, RayRepresentatives S r f := by
  have h (l : Set Point) : ∃ a, l ∈ incidentLines S r 3 → a ∈ S ∧ r ≠ a ∧ line r a = l := by
    by_cases hl : l ∈ incidentLines S r 3
    · obtain ⟨⟨hi,hc⟩,h⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
      have hh : 0 < ((pointsOn S l).erase r).card := by
        rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hr,h⟩),hc]
        decide
      obtain ⟨a,ha⟩ := card_pos.mp hh
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      obtain ⟨ha,ha'⟩ := mem_pointsOn.mp ha
      exact ⟨a,fun _ => ⟨ha,hne.symm,(line_unique hi h ha' hne.symm).symm⟩⟩
    exact ⟨r,fun h => False.elim (hl h)⟩
  choose f hf using h
  exact ⟨f,hf⟩

theorem grid_of_paired_ray (hs : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hr : r ∈ S) (hn : r ∉ isolated S) {f : Set Point → Point} (hf : RayRepresentatives S r f)
    (hl : l ∈ pairedRays S r) :
    ∃ q c u, ArcGrid S (f l) q r c u m ∧ l = line (f l) q := by
  obtain ⟨hl,hc⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂,he⟩ := hf _ hl
  obtain ⟨hs',he'⟩ := ray_before_erase hr hn hl
  have heq := eq_of_subset_of_card_le hs' (he'.trans_le hc)
  have hp : f l ∈ pointsOn (isolated S) l := by
    rw [heq]
    exact mem_erase.mpr ⟨h₂.symm,mem_pointsOn.mpr ⟨h₁,Eq.mp (congrArg (fun d => f l ∈ d) he) (right_mem_line r (f l))⟩⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn (isolated S) l).erase (f l)).card by
    rw [card_erase_of_mem hp]
    omega)
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨hp,hp'⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hq'⟩ := mem_pointsOn.mp hq
  obtain ⟨⟨hi,_⟩,hl'⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
  have hline := line_unique hi hp' hq' hne.symm
  obtain ⟨b,c,u,g⟩ := arc_grid hs hm hh hp hq hne.symm
  have he₀ : r ∈ pointsOn S (line (f l) q) := mem_pointsOn.mpr ⟨hr,hline ▸ hl'⟩
  rw [g.on_axis,mem_insert,mem_insert,mem_singleton] at he₀
  have hb := (he₀.resolve_left h₂).resolve_left (fun e => hn (e.symm ▸ hq))
  exact ⟨q,c,u,hb.symm ▸ g,hline⟩

theorem choose_colour {α : Type} {A L : Finset α} (P : α → Prop)
    (hs : A ⊆ L) (hc : k < A.card) (hl : 2*k < L.card) :
    ∃ a ∈ A, k ≤ ((L.erase a).filter fun b => P b = P a).card := by
  by_contra! h
  have ht (a : α) (ha : a ∈ A) : (L.filter fun b => P b = P a).card ≤ k := by
    have he := h a ha
    have hm : a ∈ L.filter fun b => P b = P a := mem_filter.mpr ⟨hs ha,rfl⟩
    rw [filter_erase,card_erase_of_mem hm] at he
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have hw := ht a ha
  obtain ⟨b,hb,hb'⟩ := not_subset.mp
    (show ¬ A ⊆ L.filter fun b => P b = P a from fun e => hc.not_ge ((card_le_card e).trans hw))
  have hb'' : P b ≠ P a := fun e => hb' (mem_filter.mpr ⟨hs hb,e⟩)
  have hsub : L ⊆ (L.filter fun c => P c = P a) ∪ (L.filter fun c => P c = P b) := by
    intro c hc
    rw [mem_union,mem_filter,mem_filter,and_iff_right hc,and_iff_right hc]
    by_cases e : P a <;> by_cases f : P b <;> by_cases g : P c <;> simp_all
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := ht b hb
  omega

end Orchard.Wiring

#print axioms Orchard.Wiring.pairedRays_bound
#print axioms Orchard.Wiring.grid_of_paired_ray
#print axioms Orchard.Wiring.choose_colour
