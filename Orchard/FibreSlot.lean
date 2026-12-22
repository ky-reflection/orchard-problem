import Orchard.WiringAligned

/-!
# Locating aligned slots from singleton fibres

Only the singleton fibres affect the parity of the number of wires
strictly below a double fibre. If this number is even, every
lexicographic enumeration places the two wires in a common slot.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {Z X : α → ℝ} {a b : α} {v : ℕ → α} {i : ℕ}

def below (T : Finset α) (Z : α → ℝ) (a : α) := (T.filter fun x => Z x < Z a).card
def singles (T : Finset α) (Z : α → ℝ) :=
  T.filter fun a => (T.filter fun b => Z b = Z a).card = 1

theorem singles_parity (hc : ∀ a ∈ T, (T.filter fun b => Z b = Z a).card ≤ 2) (a : α) :
    below T Z a % 2 = ((singles T Z).filter fun x => Z x < Z a).card % 2 := by
  let L := T.filter fun b => Z b < Z a
  let B := singles T Z
  have he : Twice (L.filter fun b => b ∉ B) Z := by
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hb,hb₀⟩ := mem_filter.mp hb
    have h₁ : (T.filter fun x => Z x = Z b).card ≠ 1 :=
      fun e => hb' (mem_filter.mpr ⟨hb,e⟩)
    have h₂ := card_pos.mpr (show (T.filter fun x => Z x = Z b).Nonempty from
      ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩)
    have := hc b hb
    have he : ((L.filter fun x => x ∉ B).filter fun x => Z x = Z b) =
        T.filter fun x => Z x = Z b := by
      ext x
      simp only [L,B,singles,mem_filter]
      constructor
      · exact fun h => ⟨h.1.1.1,h.2⟩
      rintro ⟨hx,hz⟩
      rw [hz]
      exact ⟨⟨⟨hx,hb₀⟩,fun h => h₁ h.2⟩,rfl⟩
    rw [he]
    omega
  have ht : L.filter (fun x => x ∈ B) = B.filter fun x => Z x < Z a := by
    ext b
    simp only [L,B,singles,mem_filter]
    tauto
  have hp := card_filter_add_card_filter_not (s := L) (fun b => b ∈ B)
  have hd := he.below (Z a)
  have hh : ((L.filter fun x => x ∉ B).filter fun x => Z x < Z a) =
      L.filter fun x => x ∉ B := filter_true_of_mem fun _ hx =>
        (mem_filter.mp (mem_filter.mp hx).1).2
  rw [ht] at hp
  rw [hh] at hd
  change L.card % 2 = (B.filter fun x => Z x < Z a).card % 2
  omega

theorem below_lt (ha : a ∈ T) (he : Z a < Z b) : below T Z a < below T Z b := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hx'.trans he⟩
  intro h
  exact (lt_irrefl _ ((mem_filter.mp (h (mem_filter.mpr ⟨ha,he⟩))).2))

theorem below_injective (ha : a ∈ T) (hb : b ∈ T) (he : below T Z a = below T Z b) :
    Z a = Z b := by
  rcases lt_trichotomy (Z a) (Z b) with h|h|h
  · exact False.elim ((below_lt ha h).ne he)
  · exact h
  exact False.elim ((below_lt hb h).ne he.symm)

theorem below_boundary (hf : (T.filter fun b => Z b = Z a).card = 2) :
    below T Z a + 2 = (T.filter fun b => Z b ≤ Z a).card := by
  have hs : (T.filter fun b => Z b ≤ Z a) =
      (T.filter fun b => Z b < Z a) ∪ (T.filter fun b => Z b = Z a) := by
    ext b
    simp only [mem_filter,mem_union]
    grind
  have hd : Disjoint (T.filter fun b => Z b < Z a) (T.filter fun b => Z b = Z a) := by
    exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.ne (mem_filter.mp h').2
  rw [hs,card_union_of_disjoint hd,hf,below]

theorem Indexed.in_fibre (hv : Indexed T (Before Z X) v)
    (hf : (T.filter fun b => Z b = Z a).card = 2)
    (h₁ : below T Z a ≤ i) (h₂ : i < below T Z a + 2) :
    Z (v i) = Z a := by
  have hhi := below_boundary hf
  have hi : i < T.card := h₂.trans_le (hhi.trans_le (card_filter_le _ _))
  rcases lt_trichotomy (Z (v i)) (Z a) with h|h|h
  · have hs : range (i+1) ⊆ (range T.card).filter fun j => Z (v j) < Z a := by
      intro j hj
      have hj := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rcases lt_or_eq_of_le (by omega : j ≤ i) with hji|rfl
      · have hu := (hv.order j (by omega) i hi).mpr hji
        unfold Before at hu
        grind
      exact h
    have hc := card_le_card hs
    rw [card_range,hv.relabel.filter_card (Q := fun b => Z b < Z a) (fun _ _ => Iff.rfl)] at hc
    unfold below at h₁
    omega
  · exact h
  have hs : (range T.card).filter (fun j => Z (v j) ≤ Z a) ⊆ range i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_range.mpr ((hv.order j (mem_range.mp hj) i hi).mp (.inl (hj'.trans_lt h)))
  have hc := card_le_card hs
  rw [card_range,hv.relabel.filter_card (Q := fun b => Z b ≤ Z a) (fun _ _ => Iff.rfl)] at hc
  omega

theorem aligned_fibre (hf : (T.filter fun b => Z b = Z a).card = 2)
    (he : below T Z a % 2 = 0) :
    2*(below T Z a/2)+1 < T.card ∧
    ∀ X : α → ℝ, ∀ v, Indexed T (Before Z X) v →
      Z (v (2*(below T Z a/2))) = Z (v (2*(below T Z a/2)+1)) := by
  have := (below_boundary hf).trans_le (card_filter_le _ _)
  refine ⟨by omega,fun _ _ hv => ?_⟩
  exact (hv.in_fibre hf (by omega) (by omega)).trans (hv.in_fibre hf (by omega) (by omega)).symm

end Orchard.Wiring

#print axioms Orchard.Wiring.singles_parity
#print axioms Orchard.Wiring.aligned_fibre
