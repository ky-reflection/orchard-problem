import Orchard.RestoreLines
import Orchard.GroupModel

/-!
# Charging an ordinary secant to one nonflex tangent label

Every ordinary line of a complete labelled coset has a repeated
completion. The repeated label determines both members and therefore
the line. The same injection counts ordinary lines with both points
in a prescribed retained subset.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Restoration

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S P B : Finset Point} {g : Point → G} {κ : G} {L : Finset (Set Point)}

def pointOfLabel (P : Finset Point) (g : Point → G) (x : G) : Point :=
  if h : ∃ p ∈ P, g p = x then h.choose else 0

theorem pointOfLabel_eq (h : GroupModel P κ g) {p : Point} (hp : p ∈ P) :
    pointOfLabel P g (g p) = p := by
  have he : ∃ q ∈ P, g q = g p := ⟨p,hp,rfl⟩
  rw [pointOfLabel, dite_eq_left he]
  exact h.inj he.choose_spec.1 hp he.choose_spec.2

def tangentLine (P : Finset Point) (κ : G) (g : Point → G) (x : G) : Set Point :=
  line (pointOfLabel P g x) (pointOfLabel P g (κ - (x+x)))

theorem tangent_mem (h : GroupModel P κ g) (hb : B ⊆ P) {p q : Point} {l : Set Point}
    (hl : IsLine l) (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) (hpl : p ∈ l) (hql : q ∈ l)
    (he : κ - (g p + g q) = g p) :
    l ∈ ((tangentPoints κ (B.image g)) \ (flexes κ (B.image g))).image (tangentLine P κ g) := by
  have he' : κ - (g p + g p) = g q := by
    rw [sub_eq_iff_eq_add.mp he]
    abel
  have hp' := mem_image_of_mem g hp
  have hne : g q ≠ g p := fun hh => hpq (h.inj (hb hp) (hb hq) hh.symm)
  refine mem_image.mpr ⟨g p, mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_filter.mpr ⟨hp', he'.symm ▸ mem_image_of_mem g hq⟩
  · intro hm
    exact hne (he'.symm.trans (mem_flexes.mp hm).2)
  · rw [tangentLine, he', pointOfLabel_eq h (hb hp), pointOfLabel_eq h (hb hq)]
    exact (line_unique hl hpl hql hpq).symm

theorem tangent_le (h : GroupModel P κ g) (hc : CompletionClosed κ (P.image g))
    (hb : B ⊆ P) (hl : L ⊆ ordinaryLines P)
    (hn : ∀ l ∈ L, 2 ≤ (pointsOn B l).card) :
    L.card + (flexes κ (B.image g)).card ≤ (tangentPoints κ (B.image g)).card := by
  have hs : L ⊆ ((tangentPoints κ (B.image g)) \ (flexes κ (B.image g))).image
      (tangentLine P κ g) := by
    intro l hm
    obtain ⟨hi, he⟩ := mem_ordinaryLines.mp (hl hm)
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (hn l hm)
    obtain ⟨hp, hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hq, hql⟩ := mem_pointsOn.mp hq
    by_cases hx : κ - (g p + g q) = g p
    · exact tangent_mem h hb hi hp hq hpq hpl hql hx
    by_cases hy : κ - (g p + g q) = g q
    · rw [add_comm] at hy
      exact tangent_mem h hb hi hq hp hpq.symm hql hpl hy
    have hp' := mem_image_of_mem g (hb hp)
    have hq' := mem_image_of_mem g (hb hq)
    have ht := (h.triple_iff (hb hp) (hb hq) hpq).mpr (mem_completionPairs.mpr
      ⟨hp', hq', hc _ hp' _ hq', fun e => hpq (h.inj (hb hp) (hb hq) e), hx, hy⟩)
    rw [line_unique hi hpl hql hpq] at he
    have := (mem_tripleLines.mp ht).2
    omega
  have ht := (card_le_card hs).trans card_image_le
  exact (Nat.add_le_add_right ht _).trans_eq
    (card_sdiff_add_card_eq_card (flexes_subset_tangentPoints κ (B.image g)))

theorem ordinary_closed (h : GroupModel P κ g) (hc : CompletionClosed κ (P.image g)) :
    (ordinaryLines P).card ≤ P.card := by
  have ht := tangent_le h hc (Subset.refl P) (Subset.refl (ordinaryLines P))
    (fun _ hm => (mem_ordinaryLines.mp hm).2.ge)
  have hm := card_le_card (show tangentPoints κ (P.image g) ⊆ P.image g from filter_subset _ _)
  rw [h.card_labels] at hm
  omega

theorem twos_chords (S : Finset Point) (h : GroupModel P κ g)
    (hc : CompletionClosed κ (P.image g)) :
    (twos S P).card + (flexes κ ((S ∩ P).image g)).card ≤
      (chords S P).card + (tangentPoints κ ((S ∩ P).image g)).card := by
  let L := twos S P \ chords S P
  have h₂ (l : Set Point) (hl : l ∈ L) : (pointsOn (S ∩ P) l).card = 2 :=
    (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hs : L ⊆ ordinaryLines P := by
    intro l hl
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hl
    have hm : ¬ 3 ≤ (pointsOn P l).card := fun hh => hn (mem_filter.mpr ⟨ht,hh⟩)
    have hh := h₂ l hl
    have := points_mono (show S ∩ P ⊆ P from inter_subset_right) l
    exact mem_ordinaryLines.mpr ⟨(mem_tripleLines.mp (mem_filter.mp ht).1).1, by omega⟩
  have hu := tangent_le h hc inter_subset_right hs (fun l hm => (h₂ l hm).ge)
  have he : L.card + (chords S P).card = (twos S P).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Orchard.Restoration

#print axioms Orchard.Restoration.tangent_le
#print axioms Orchard.Restoration.ordinary_closed
#print axioms Orchard.Restoration.twos_chords
