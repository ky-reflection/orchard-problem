import research.translation.CanonicalModel

/-! The reverse inequality is valid for every cardinality and every
complete coset. No stability hypothesis is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)

variable {S A : Finset Point} {H H' : Finset Homogeneous} {b : ℕ}

theorem pair_balance (S : Finset Point) :
    6 * triples S + 2 * defects S + S.card = S.card * S.card := by
  rw [pair_equation]
  cases S.card with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; ring

/-- At fixed x, the lost completions inject into the holes. Summing
over x is exactly the complementary missing pairs identity. -/
theorem subset_defect {G : Type*} [AddCommGroup G] [DecidableEq G]
    {κ : G} {f : Point → G} {B : Finset G} (hm : GroupModel A κ f)
    (cl : CompletionClosed κ B) (sub : A.image f ⊆ B) :
    2 * defects A ≤ 2 * A.card + A.card * (B \ A.image f).card := by
  have ident := card_missingPairs_identity κ (A.image f)
  have bound := cl.complementary sub
  have tang : (tangentPoints κ (A.image f)).card ≤ (A.image f).card := card_filter_le _ _
  rw [← hm.count, hm.card_labels] at ident
  rw [hm.card_labels] at bound tang
  have := pair_balance A
  omega

theorem retained_defect (S : Finset Point) (par : Parent H) :
    2 * defects (retained S H) ≤
      2 * (retained S H).card + (retained S H).card * (H \ S.image lift).card := by
  obtain ⟨C,o,B,_,closed,rfl⟩ := par
  let _ := asGroup o (medial C)
  have hm := (group_model o (medial C) S).restrict (retained_smooth S B)
  have sub : (retained S (B.image Pt.rep)).image (label o) ⊆ B := by
    rw [retained_labels]; exact inter_subset_right
  have h := subset_defect hm closed sub
  rw [retained_labels,sdiff_inter_self_right,hole_count] at h
  exact h

/-- Destroyed triples use disjoint groups of three old points. -/
theorem insertion_cost {p : Point} (hp : p ∉ S) :
    defects (insert p S) ≤ defects S + 2*S.card := by
  have q := card_partners (mem_insert_self p S) 4 (by decide)
  have k : (partners (insert p S) p 4).card ≤ ((insert p S).erase p).card :=
    card_filter_le _ _
  rw [q,show 4 = 3+1 by rfl,incidentLines_insert hp (by decide),erase_insert hp] at k
  have h := pair_balance (insert p S)
  rw [card_insert_of_notMem hp,add_mul,mul_add,one_mul,mul_one] at h
  have s := pair_balance S
  have t := triples_insert hp
  omega

/-- Sum the one-point costs before replacing the intermediate sizes by n. -/
theorem extension_cost (h : A ⊆ S) :
    defects S + A.card*A.card + S.card ≤ defects A + S.card*S.card + A.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S ⊆ A
    · rw [Subset.antisymm h eq]
    obtain ⟨x,hx,n⟩ := not_subset.mp eq
    have sub : A ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => n (e ▸ hy),h hy⟩
    have u := ih (S.erase x) (erase_ssubset hx) sub
    have v := insertion_cost (notMem_erase x S)
    rw [insert_erase hx] at v
    have k : S.card*S.card =
        (S.erase x).card * (S.erase x).card + 2*(S.erase x).card + 1 := by
      have e := card_erase_add_one hx
      conv_lhs => rw [← e]
      ring
    rw [k]
    have := card_erase_add_one hx
    omega

/-- r is the number of absent projective points and e the number of
exterior originals. Their contributions have different coefficients. -/
theorem weighted_edit_bound (S : Finset Point) (par : Parent H) :
    let a := (retained S H).card
    let r := (H \ S.image lift).card
    let e := (S.image lift \ H).card
    2*defects S + 2*e*(e+2) ≤ 2*S.card + a*r + 4*S.card*e := by
  dsimp only
  have k := retained_defect S par
  have l := extension_cost (retained_subset S H)
  have m := outside_count S H
  nlinarith only [k,l,congrArg (fun x : ℕ => x*x) m,m,
    congrArg (fun x : ℕ => x * (S.image lift \ H).card) m]

theorem edit_bound (S : Finset Point) (par : Parent H) :
    defects S ≤ S.card + 2*S.card*edits S H := by
  have k := weighted_edit_bound S par
  dsimp only at k
  rw [edits_eq,mul_add]
  have h : (retained S H).card * (H \ S.image lift).card ≤
      S.card * (H \ S.image lift).card :=
    Nat.mul_le_mul_right _ (card_le_card (retained_subset S H))
  rw [mul_assoc 4] at k
  rw [mul_assoc 2,mul_assoc 2]
  omega

end Orchard.RealRows.TheoremC
