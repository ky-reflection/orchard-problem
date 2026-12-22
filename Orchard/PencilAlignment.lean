import Orchard.PencilRays
import Orchard.ShortAxes

/-!
# Excluding degree six in the 19-point candidate

A vertex of degree six has six triple rays. The ordinary degree
sum forces at least nine isolated points, so at least three rays
contain an isolated pair. A ray of this kind belongs to a colour
class of size at least three. The other two rays in its class give
two aligned slots. The event parity bound forbids them.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S : Finset Point} {p q r c : Point} {u : ℝ} {k m : ℕ}

namespace ArcGrid
variable (g : ArcGrid S p q r c u m)
include g
local notation "T" => off S p q
local notation "Z" => (axisX p q c u + axisY p q c u)

theorem aligned_rays {L : Finset (Set Point)} {f : Set Point → Point}
    (hf : RayRepresentatives S r f)
    (hs : L ⊆ (incidentLines S r 3).erase (line p q))
    (hc : ∀ l ∈ L, (0 < pencilWeight S r p) = (0 < pencilWeight S r (f l))) :
    ∃ J, J.card = L.card ∧ Aligned T Z J := by
  have ht (l : Set Point) (hl : l ∈ L) :
      f l ∈ T ∧ r ≠ f l ∧ line r (f l) = l ∧ line r (f l) ∈ tripleLines S := by
    obtain ⟨hne,hl'⟩ := mem_erase.mp (hs hl)
    obtain ⟨ha,hr,he⟩ := hf _ hl'
    refine ⟨mem_off.mpr ⟨ha,?_⟩,hr,he,?_⟩
    · intro h
      exact hne (he.symm.trans
        (line_unique (l := line p q) ⟨_,_,g.ne,rfl⟩ (mem_pointsOn.mp g.blocker).2 h hr).symm)
    rw [he]
    exact (mem_filter.mp hl').1
  have he (l : Set Point) (hl : l ∈ L) : below T Z (f l) % 2 = 0 :=
    g.pencil_alignment (ht _ hl).1 (ht _ hl).2.2.2 (hc _ hl)
  let index (l : Set Point) := below T Z (f l) / 2
  refine ⟨L.image index,card_image_iff.mpr ?_,?_⟩
  · intro l hl d hd hi
    have hl' := he _ hl
    have hd' := he _ hd
    unfold index at hi
    obtain ⟨ha,hra,he₁,h₁⟩ := ht _ hl
    obtain ⟨hb,hrb,he₂,_⟩ := ht _ hd
    have hcoord : Z (f d) = Z (f l) := below_injective hb ha (by omega)
    rw [diagonal_eq] at hcoord
    have hcol := (diagonal_eq_iff (mem_off.mp g.third).2 (mem_off.mp ha).2 (mem_off.mp hb).2
      g.first_eq g.second_eq).mp hcoord
    exact (he₁.symm.trans (line_unique (mem_tripleLines.mp h₁).1
      (left_mem_line _ _) hcol hrb)).trans he₂
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,_,_,h₁⟩ := ht _ hl
  have hh := g.fibre_size ha
  rw [(mem_tripleLines.mp h₁).2] at hh
  exact aligned_fibre (he := he _ hl) (by omega)

end ArcGrid

theorem choose_aligned (hs : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hr : r ∈ S) (hn : r ∉ isolated S) (hk : k < (pairedRays S r).card)
    (hl : 2*k < (incidentLines S r 3).card) :
    ∃ p q c u J, ArcGrid S p q r c u m ∧ k ≤ J.card ∧
      Aligned (off S p q) (axisX p q c u + axisY p q c u) J := by
  obtain ⟨f,hf⟩ := ray_representatives hr
  let P (l : Set Point) := 0 < pencilWeight S r (f l)
  obtain ⟨l,h₁,h₂⟩ := choose_colour P (filter_subset _ _) hk hl
  obtain ⟨q,c,u,g,he⟩ := grid_of_paired_ray hs hm hh hr hn hf h₁
  let L := ((incidentLines S r 3).erase l).filter fun b => P b = P l
  have hsub : L ⊆ (incidentLines S r 3).erase (line (f l) q) := by
    have ht : L ⊆ (incidentLines S r 3).erase l := filter_subset _ _
    exact ht.trans (by rw [← he])
  obtain ⟨J,hJ,hA⟩ := g.aligned_rays hf hsub (fun _ h => (mem_filter.mp h).2.symm)
  exact ⟨f l,q,c,u,J,g,h₂.trans hJ.symm.le,hA⟩

theorem pencil_bound (hs : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hr : r ∈ S) (hn : r ∉ isolated S)
    (hl : 2*k < (incidentLines S r 3).card)
    (hb : ∀ p q c u J, ArcGrid S p q r c u m →
      Aligned (off S p q) (axisX p q c u + axisY p q c u) J → J.card < k) :
    (pairedRays S r).card ≤ k ∧ (isolated S).card ≤ (incidentLines S r 3).card + k := by
  have hp : (pairedRays S r).card ≤ k := by
    by_contra! hk
    obtain ⟨p,q,c,u,J,g,hk',ha⟩ := choose_aligned hs hm hh hr hn hk hl
    exact (hb p q c u J g ha).not_ge hk'
  exact ⟨hp,(pairedRays_bound hr hn).trans (Nat.add_le_add_left hp _)⟩

end Orchard.Wiring

namespace Orchard.Small
open Wiring

variable {S : Finset Point} {r : Point}

theorem degree_19_53 (hn : S.card = 19) (ht : 53 ≤ triples S) (hr : r ∈ S) :
    defectDegree S r ≤ 4 := by
  obtain ⟨hh,_,ho,_⟩ := remaining_19 hn ht
  have hu := (short_19_53 hn ht).2 r hr
  have hd : (incidentLines S r 2).card = defectDegree S r := ordinary_degree_eq hr hh
  have hi := incident_partition hr
  have hc := odd_degree_cap (by omega) hr
  rw [defects_eq_ordinary hh] at hc
  by_contra! h
  have hd' : (incidentLines S r 2).card = 6 := by omega
  have hr' : r ∉ isolated S := fun e => h.not_ge (by have := (mem_filter.mp e).2; omega)
  have hb := pencil_bound (m := 8) (k := 2) hn (by decide) hh hr hr' (by omega)
    (fun _ _ _ _ _ g ha => Nat.lt_succ_of_le (g.no_two_aligned ho hd' ha))
  omega

end Orchard.Small

#print axioms Orchard.Wiring.ArcGrid.aligned_rays
#print axioms Orchard.Wiring.choose_aligned
#print axioms Orchard.Wiring.pencil_bound
#print axioms Orchard.Small.degree_19_53
