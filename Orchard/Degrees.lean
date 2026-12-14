import Orchard.Budget
import Orchard.EditPoints

/-!
# Local and global defect degrees

The graph of defective pairs joins two distinct originals exactly when
their affine line is ordinary or contains at least four originals.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

def partners (S : Finset Point) (p : Point) (m : ℕ) : Finset Point :=
  (S.erase p).filter fun q => line p q ∈ linesOfSize S m

def defectNeighbors (S : Finset Point) (p : Point) : Finset Point :=
  (S.erase p).filter fun q => line p q ∉ tripleLines S

def defectDegree (S : Finset Point) (p : Point) : ℕ := (defectNeighbors S p).card

variable {S : Finset Point} {p q : Point}

theorem card_partners (hp : p ∈ S) (m : ℕ) (hm : 2 ≤ m) :
    (partners S p m).card = (m - 1) * (incidentLines S p m).card := by
  have hmapped : (↑(partners S p m) : Set Point).MapsTo (line p) ↑(incidentLines S p m) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2, left_mem_line _ _⟩
  rw [card_eq_sum_card_fiberwise hmapped, Nat.mul_comm]
  apply sum_const_nat
  intro l hl
  obtain ⟨⟨his, hc⟩, hpl⟩ := (mem_incidentLines hm).mp hl
  have h : ((partners S p m).filter fun q => line p q = l) = (pointsOn S l).erase p := by
    ext q
    simp only [partners, mem_filter, mem_erase, mem_pointsOn]
    constructor
    · rintro ⟨⟨hq, _⟩, rfl⟩
      exact ⟨hq.1, hq.2, right_mem_line _ _⟩
    · rintro ⟨hne, hq, hql⟩
      have eq := line_unique his hpl hql hne.symm
      exact ⟨⟨⟨hne, hq⟩, eq ▸ (mem_filter.mp hl).1⟩, eq.symm⟩
  rw [h, card_erase_of_mem (mem_pointsOn.mpr ⟨hp, hpl⟩), hc]

theorem incident_partition (hp : p ∈ S) :
    2 * (incidentLines S p 3).card + defectDegree S p = S.card - 1 := by
  have h := card_filter_add_card_filter_not (s := S.erase p)
    (fun q => line p q ∈ tripleLines S)
  rw [card_erase_of_mem hp] at h
  change (partners S p 3).card + defectDegree S p = _ at h
  rw [card_partners hp 3 (by decide)] at h
  exact h

theorem defectNeighbors_eq_ordinary (hp : p ∈ S) (hh : highLines S = ∅) :
    defectNeighbors S p = partners S p 2 := by
  ext q
  simp only [defectNeighbors, partners, mem_filter]
  by_cases hq : q ∈ S.erase p
  · have hne := (mem_erase.mp hq).1.symm
    have hl : line p q ∈ lines S :=
      mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp, (mem_erase.mp hq).2, hne⟩, rfl⟩
    have hb := (mem_lines.mp hl).2
    have hlt : (pointsOn S (line p q)).card < 4 := by
      by_contra! h
      have hm : line p q ∈ highLines S := mem_filter.mpr ⟨hl, h⟩
      simp [hh] at hm
    simp only [tripleLines, linesOfSize, mem_filter, hq, hl, true_and]
    omega
  · simp [hq]

theorem incident_partition_no_high (hp : p ∈ S) (hh : highLines S = ∅) :
    2 * (incidentLines S p 3).card + (incidentLines S p 2).card = S.card - 1 := by
  have h := incident_partition hp
  rw [defectDegree, defectNeighbors_eq_ordinary hp hh,
    card_partners hp 2 (by decide), show 2 - 1 = 1 by rfl, one_mul] at h
  exact h

theorem degree_parity (hp : p ∈ S) :
    defectDegree S p % 2 = (S.card - 1) % 2 := by
  have := incident_partition hp
  omega

theorem degree_pos_of_even (hp : p ∈ S) (hn : S.card % 2 = 0) :
    1 ≤ defectDegree S p := by
  have := degree_parity hp
  have := card_pos.mpr (show S.Nonempty from ⟨p, hp⟩)
  omega

theorem mem_defectNeighbors (hp : p ∈ S) :
    q ∈ defectNeighbors S p ↔ (p, q) ∈ defectPairs S := by
  simp only [defectNeighbors, defectPairs, mem_filter, mem_offDiag, mem_erase]
  exact ⟨fun h => ⟨⟨hp, h.1.2, h.1.1.symm⟩, h.2⟩,
    fun h => ⟨⟨h.1.2.2.symm, h.1.2.1⟩, h.2⟩⟩

theorem defectPairs_symm (h : (p, q) ∈ defectPairs S) : (q, p) ∈ defectPairs S := by
  obtain ⟨hp, hq, he, hc⟩ := mem_defectPairs.mp h
  have eq := line_unique (l := line p q) ⟨p, q, he, rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) he.symm
  exact mem_defectPairs.mpr ⟨hq, hp, he.symm, by simpa only [← eq] using hc⟩

theorem sum_defectDegree (S : Finset Point) :
    ∑ p ∈ S, defectDegree S p = 2 * defects S := by
  have hm : (↑(defectPairs S) : Set (Point × Point)).MapsTo Prod.fst ↑S :=
    fun _ h => (mem_defectPairs.mp h).1
  rw [← card_defectPairs, card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro p hp
  unfold defectDegree
  apply card_bij (fun q _ => (p, q))
  · exact fun q hq => mem_filter.mpr ⟨(mem_defectNeighbors hp).mp hq, rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he
  · rintro ⟨r, q⟩ h
    obtain ⟨hr, he⟩ := mem_filter.mp h
    change r = p at he
    subst r
    exact ⟨q, (mem_defectNeighbors hp).mpr hr, rfl⟩

theorem sum_incident_triples (S : Finset Point) :
    ∑ p ∈ S, (incidentLines S p 3).card = 3 * triples S := by
  have he : ∑ p ∈ S, (2 * (incidentLines S p 3).card + defectDegree S p) =
      S.card * (S.card - 1) := sum_const_nat fun _ hp => incident_partition hp
  rw [sum_add_distrib, ← mul_sum, sum_defectDegree, ← pair_equation] at he
  omega

end Orchard

#print axioms Orchard.incident_partition
#print axioms Orchard.incident_partition_no_high
#print axioms Orchard.degree_parity
#print axioms Orchard.sum_defectDegree
#print axioms Orchard.sum_incident_triples
