import research.translation.PCut
import research.translation.PConcentrate
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {M H : Finset Homogeneous} {G : Homogeneous → Rechart} {t L : ℕ}

def joints (S : Finset Point) (M : Finset Homogeneous) :=
  (∀ O ∈ M, Normal O) ∧ ∀ A ∈ axes S, ∀ B ∈ axes S, A ≠ B →
    ∃ O ∈ M, On O A ∧ On O B

theorem all_joints (S : Finset Point) : ∃ M, joints S M := by
  have e (a : Set Point × Set Point) (ha : a ∈ (axes S ×ˢ axes S).filter (fun z => z.1 ≠ z.2)) :
      ∃ O, Normal O ∧ On O a.1 ∧ On O a.2 := by
    obtain ⟨h,n⟩ := mem_filter.mp ha
    obtain ⟨u,v⟩ := mem_product.mp h
    exact meet (ax u) (ax v) n
  let _ : Nonempty Homogeneous := ⟨⟨0,0,0⟩⟩
  choose! f hf using e
  refine ⟨((axes S ×ˢ axes S).filter (fun z => z.1 ≠ z.2)).image f,?_,?_⟩
  · intro O ho
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
    exact (hf a ha).1
  intro A ha B hb n
  have c : (A,B) ∈ (axes S ×ˢ axes S).filter (fun z => z.1 ≠ z.2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,n⟩
  exact ⟨_,mem_image_of_mem _ c,(hf _ c).2⟩

def heavy (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) :=
  M.filter fun O => L ≤ (reach S t O).card

theorem heavy_bound (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) :
    (heavy S t L M).card * L ≤ ∑ O ∈ M, (reach S t O).card := by
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun i hi => show L ≤ (reach S t i).card from
    (mem_filter.mp hi).2)).trans (sum_le_sum_of_subset (filter_subset _ _))

def rare (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) (x y : Point) :=
  ∃ O ∈ M, (reach S t O).card < L ∧ x ∈ reach S t O ∧ y ∈ reach S t O

theorem rare_bound (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) :
    Grid.mass S S (rare S t L M) ≤ L * ∑ O ∈ M, (reach S t O).card := by
  let f := reach S t
  let R := M.filter fun O => (f O).card < L
  rw [Grid.rowCount,mul_sum]
  calc
    _ ≤ ∑ x ∈ S, ∑ O ∈ R, if x ∈ f O then (f O).card else 0 := by
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      apply le_trans _ (card_biUnion_le (s := R.filter (fun O => x ∈ f O)) (t := f))
      apply card_le_card
      intro y hy
      obtain ⟨_,O,m,k,a,b⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨O,mem_filter.mpr ⟨mem_filter.mpr ⟨m,k⟩,a⟩,b⟩
    _ ≤ ∑ O ∈ R, L * (f O).card := by
      rw [sum_comm]
      apply sum_le_sum
      intro O ho
      rw [← sum_filter,sum_const,smul_eq_mul]
      have sub : (S.filter fun x => x ∈ f O) ⊆ f O := fun _ h => (mem_filter.mp h).2
      exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (Nat.le_of_lt (mem_filter.mp ho).2))
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

def charge (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) (G : Homogeneous → Rechart)
    (x y : Point) := rare S t L M x y ∨ x ∈ excluded S t G (heavy S t L M)

theorem charge_bound (S : Finset Point) (t L : ℕ) (M : Finset Homogeneous) (G) :
    Grid.mass S S (charge S t L M G) ≤ L * (∑ O ∈ M, (reach S t O).card) +
    S.card * (excluded S t G (heavy S t L M)).card := by
  apply (mass_or S (rare S t L M) (fun x _ => x ∈ excluded S t G (heavy S t L M))).trans
  apply Nat.add_le_add (rare_bound _ _ _ _)
  rw [Grid.transpose,Grid.rowCount,sum_const,smul_eq_mul]
  have aux (F : Point → Prop) (W : Finset Point) (u : ∀ x, F x → x ∈ W) :
      (S.filter F).card ≤ W.card := card_le_card fun x h => u x (mem_filter.mp h).2
  exact Nat.mul_le_mul_left _ (aux (fun x => x ∈ excluded S t G (heavy S t L M)) _ (fun _ h => h))

def core (S : Finset Point) (t : ℕ) (G : Homogeneous → Rechart) (H : Finset Homogeneous) (O) :=
  active S t (G O) \ excluded S t G H

theorem cut_mem (ho : O ∈ H) (hp : P ∈ H) (ne : O ≠ P)
    (e : x ∈ joinSet S O P ∨ x ∈ active S t (G O) ∩ active S t (G P)) :
    x ∈ excluded S t G H := by
  refine mem_biUnion.mpr ⟨O,ho,mem_biUnion.mpr ⟨P,hp,?_⟩⟩
  rw [cut,ite_eq_right ne]
  exact mem_union.mpr e

theorem disjoint_core (S : Finset Point) (t : ℕ) (G : Homogeneous → Rechart) (H : Finset Homogeneous) (O) (ho : O ∈ H) (P) (hp : P ∈ H)
    (x) (hx : x ∈ core S t G H O) (hy : x ∈ core S t G H P) : O = P := by
  by_contra ne
  exact (mem_sdiff.mp hx).2 (cut_mem ho hp ne
    (.inr (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)))

end Orchard.RealRows.TheoremC.Pencil
