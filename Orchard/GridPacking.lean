import Orchard.GridWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting the sites traversed by a pencil

Use all three half-open paths at every nonterminal mark, and all
three origins at a terminal mark. Discard the decreasing origin at
the two ends of each interval. The remaining recorded sites are
pairwise distinct even if a marked endpoint is tangent.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.GridWalk

variable {G α : Type*} [AddCommGroup G] [DecidableEq α]
  {κ : G} {P : Finset G} {d : G → α}

abbrev Token (α : Type*) := Σ _ : α, Σ _ : Option Bool, ℕ

variable (p : GridWalk P d)

def tokens : Finset (Token α) :=
  (gridDirections P d).sigma fun m => univ.sigma fun b => range (p.length m b)

def ends : Finset (Token α) :=
  (p.first ∪ p.last).image fun m => ⟨m,none,0⟩

theorem tokens_card :
    p.tokens.card = 2*(∑ m ∈ p.gaps, p.cost m) + 3*p.last.card := by
  unfold tokens
  rw [card_sigma,← sum_sdiff p.subset]
  change (∑ m ∈ p.gaps, _) + _ = _
  have h₁ : ∑ m ∈ p.gaps, (univ.sigma fun b => range (p.length m b)).card =
      2 * ∑ m ∈ p.gaps, p.cost m := by
    rw [two_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have hn := (mem_sdiff.mp hm).2
    rw [card_sigma,Fintype.sum_option,Fintype.sum_bool]
    simp only [card_range,length,ite_eq_right hn,Option.elim,cost]
    omega
  have h₂ : ∑ m ∈ p.last, (univ.sigma fun b => range (p.length m b)).card =
      3*p.last.card := by
    rw [mul_comm]
    apply sum_const_nat
    intro m hm
    rw [card_sigma,Fintype.sum_option,Fintype.sum_bool]
    simp only [card_range,length,ite_eq_left hm]
    rfl
  rw [h₁,h₂]

theorem ends_card : p.ends.card ≤ 2*p.last.card := by
  have hh := card_union_le p.first p.last
  rw [p.first_size,← two_mul] at hh
  exact card_image_le.trans hh

theorem site_bound (hc : CompletionClosed κ P) (hs : p.Separated κ) :
    (p.tokens \ p.ends).card ≤ P.card := by
  refine card_le_card_of_injOn
    (fun t : Token α => p.position κ t.1 t.2.1 t.2.2) ?_ ?_
  · rintro ⟨m,b,i⟩ hm
    obtain ⟨hm,_⟩ := mem_sdiff.mp hm
    exact p.position_mem hc (mem_sigma.mp hm).1 b i
  rintro ⟨m,b,i⟩ hm ⟨n,c,j⟩ hn he
  obtain ⟨hm,hm'⟩ := mem_sdiff.mp hm
  obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
  obtain ⟨hm,hb⟩ := mem_sigma.mp hm
  obtain ⟨hn,hc⟩ := mem_sigma.mp hn
  have hi := mem_range.mp (mem_sigma.mp hb).2
  have hj := mem_range.mp (mem_sigma.mp hc).2
  change p.position κ m b i = p.position κ n c j at he
  obtain ⟨rfl,hcase⟩ := hs m hm n hn b c i hi j hj he
  rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl,hend⟩
  · rfl
  cases b with
  | none => exact False.elim (hm' (mem_image.mpr ⟨m,hend,rfl⟩))
  | some b =>
    cases c with
    | none => exact False.elim (hn' (mem_image.mpr ⟨m,hend,rfl⟩))
    | some c =>
      have hbc : p.site m b = p.site m c := by
        simpa only [position,Option.elim,zero_smul,add_zero] using he
      obtain rfl := (p.point_iff hm).mp hbc
      rfl

theorem packed (hc : CompletionClosed κ P) (hs : p.Separated κ) :
    2*(∑ m ∈ p.gaps, p.cost m) + p.last.card ≤ P.card := by
  have hh := card_sdiff_add_card_inter p.tokens p.ends
  have h₁ := p.site_bound hc hs
  have h₂ := (card_le_card (show p.tokens ∩ p.ends ⊆ p.ends from inter_subset_right)).trans
    p.ends_card
  rw [p.tokens_card] at hh
  omega

end Orchard.GridWalk

#print axioms Orchard.GridWalk.tokens_card
#print axioms Orchard.GridWalk.site_bound
#print axioms Orchard.GridWalk.packed
