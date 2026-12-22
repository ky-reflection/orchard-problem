import Orchard.Degrees

/-!
# Exact cuts of the defect graph

Keep the line sizes in the original set even when taking an induced
subgraph. Each crossing edge has a unique orientation from the chosen
side to its complement. An internal edge has both orientations.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

def defectBlock (S A B : Finset Point) : Finset (Point × Point) :=
  (defectPairs S).filter fun x => x.1 ∈ A ∧ x.2 ∈ B

def cut (S A : Finset Point) : ℕ := (defectBlock S A (S \ A)).card

def internalDefects (S A : Finset Point) : ℕ := (defectBlock S A A).card / 2

variable {S A B : Finset Point} {p q : Point}

theorem mem_defectBlock {x : Point × Point} :
    x ∈ defectBlock S A B ↔ x ∈ defectPairs S ∧ x.1 ∈ A ∧ x.2 ∈ B :=
  mem_filter

theorem defectBlock_symm (h : (p, q) ∈ defectBlock S A B) :
    (q, p) ∈ defectBlock S B A := by
  obtain ⟨hd, hp, hq⟩ := mem_defectBlock.mp h
  exact mem_defectBlock.mpr ⟨defectPairs_symm hd, hq, hp⟩

theorem card_defectBlock_swap (S A B : Finset Point) :
    (defectBlock S A B).card = (defectBlock S B A).card := by
  apply card_bij (fun x _ => x.swap)
  · exact fun _ h => defectBlock_symm h
  · exact fun _ _ _ _ he => Prod.swap_injective he
  · exact fun y hy => ⟨y.swap, defectBlock_symm hy, rfl⟩

private def precedes (p q : Point) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

private theorem precedes_reverse (h : p ≠ q) : ¬ precedes p q ↔ precedes q p := by
  unfold precedes
  rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
  · simp [h₁, h₁.ne', h₁.not_gt]
  · have h₂ : p.2 ≠ q.2 := fun he => h (Prod.ext h₁ he)
    simp [h₁, le_iff_lt_or_eq, h₂.symm]
  · simp [h₁, h₁.ne', h₁.not_gt]

theorem card_defectBlock_self (S A : Finset Point) :
    (defectBlock S A A).card = 2 * internalDefects S A := by
  let D := defectBlock S A A
  let f := fun x : Point × Point => precedes x.1 x.2
  have hf (x : Point × Point) (hx : x ∈ D) : ¬ f x ↔ f x.swap :=
    precedes_reverse (mem_defectPairs.mp (mem_defectBlock.mp hx).1).2.2.1
  have he : (D.filter (fun x => ¬ f x)).card = (D.filter f).card := by
    apply card_bij (fun x _ => x.swap)
    · intro x hx
      obtain ⟨hd, hn⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨defectBlock_symm hd, (hf x hd).mp hn⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · intro x hx
      obtain ⟨hd, hn⟩ := mem_filter.mp hx
      have hd' : x.swap ∈ D := defectBlock_symm hd
      exact ⟨x.swap, mem_filter.mpr ⟨hd', (hf x.swap hd').mpr hn⟩, rfl⟩
  have h := card_filter_add_card_filter_not (s := D) f
  change D.card = 2 * (D.card / 2)
  omega

theorem card_defectBlock (hA : A ⊆ S) (B : Finset Point) :
    (defectBlock S A B).card = ∑ p ∈ A, (defectNeighbors S p ∩ B).card := by
  have hm : (↑(defectBlock S A B) : Set (Point × Point)).MapsTo Prod.fst ↑A :=
    fun _ h => (mem_defectBlock.mp h).2.1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro p hp
  apply card_bij (fun x _ => x.2)
  · rintro ⟨q, r⟩ hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    change q = p at he
    subst q
    obtain ⟨hd, _, hr⟩ := mem_defectBlock.mp hx
    exact mem_inter.mpr ⟨(mem_defectNeighbors (hA hp)).mpr hd, hr⟩
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  · intro q hq
    obtain ⟨hd, hb⟩ := mem_inter.mp hq
    exact ⟨(p, q), mem_filter.mpr ⟨mem_defectBlock.mpr
      ⟨(mem_defectNeighbors (hA hp)).mp hd, hp, hb⟩, rfl⟩, rfl⟩

theorem sum_degree_cut (hA : A ⊆ S) :
    ∑ p ∈ A, defectDegree S p = 2 * internalDefects S A + cut S A := by
  rw [← card_defectBlock_self, cut, card_defectBlock hA, card_defectBlock hA, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have he : defectNeighbors S p ∩ (S \ A) = defectNeighbors S p \ A := by
    ext q
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
      ⟨h.1, (mem_defectPairs.mp ((mem_defectNeighbors (hA hp)).mp h.1)).2.1, h.2⟩⟩
  rw [he, card_inter_add_card_sdiff]
  rfl

theorem cut_compl (hA : A ⊆ S) : cut S (S \ A) = cut S A := by
  unfold cut
  rw [Finset.sdiff_sdiff_eq_self hA, card_defectBlock_swap]

theorem defects_cut (hA : A ⊆ S) :
    defects S = internalDefects S A + internalDefects S (S \ A) + cut S A := by
  have h := sum_sdiff hA (f := defectDegree S)
  rw [sum_degree_cut (Finset.sdiff_subset (s := S) (t := A)), sum_degree_cut hA,
    cut_compl hA, sum_defectDegree] at h
  omega

theorem cut_parity (hA : A ⊆ S) : cut S A % 2 = (A.card * (S.card - 1)) % 2 := by
  have h : ∑ p ∈ A, (2 * (incidentLines S p 3).card + defectDegree S p) =
      A.card * (S.card - 1) := sum_const_nat fun _ hp => incident_partition (hA hp)
  rw [sum_add_distrib, ← mul_sum, sum_degree_cut hA] at h
  omega

theorem Violates.internal_budget (h : Violates S) (hA : A ⊆ S) :
    (defectBlock S A A).card + 8 ≤ 2 * S.card := by
  have := h.budget
  have := defects_cut hA
  rw [card_defectBlock_self]
  omega

end Orchard

#print axioms Orchard.sum_degree_cut
#print axioms Orchard.defects_cut
#print axioms Orchard.cut_parity
#print axioms Orchard.Violates.internal_budget
