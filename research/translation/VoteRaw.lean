import research.translation.VoteAbsorb

/-!
The outward test has an equivalent formulation using only ordinary
ballots. No membership filter on voters or intermediate points.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Gluing
open CommonStep (Arrow)
open Votes (Ballot)
variable {S U : Finset Point} {p x y z : Point} {D : Run} {q : ℕ → Point}

def test (S : Finset Point) (q : ℕ → Point) (x y : Point) (i : ℕ) :=
  ∃ t, Regular S x (q i) t ∧ Regular S y (q (i+1)) t

theorem test.unique {i : ℕ} (h : test S q x y i) (k : test S q x z i) : y = z := by
  obtain ⟨t,h₁,h₂⟩ := h
  obtain ⟨r,k₁,k₂⟩ := k
  obtain rfl := h₁.unique k₁
  exact h₂.swap.swap_last.unique k₂.swap.swap_last

def confirms (S : Finset Point) (q : ℕ → Point) (x : Point) (i : ℕ) :=
  Ballot S S (q i) (q (i+1)) x (q (i+1)) (q (i+2))

theorem adjacent_votes (i : ℕ) :
    confirms S q x i ↔ ∃ y, test S q x y i ∧ test S q x y (i+1) := by
  constructor
  · rintro ⟨_,_,_,_,_,y,_,t,_,r,_,a,b,c,d⟩
    exact ⟨y,⟨t,a.swap,b.swap_last.swap⟩,r,c,d.swap_last⟩
  rintro ⟨y,⟨t,a,b⟩,r,c,d⟩
  exact ⟨a.q_mem,b.q_mem,a.p_mem,b.q_mem,d.q_mem,y,b.p_mem,t,a.r_mem,r,c.r_mem,
    a.swap,b.swap.swap_last,c,d.swap_last⟩

theorem raw_iff : (∀ i, i < 8 → confirms S q x i) ↔ ∃ y, Arrow S q x y := by
  constructor
  · intro h
    obtain ⟨y,hy,_⟩ := (adjacent_votes 0).mp (h 0 (by decide))
    refine ⟨y,?_⟩
    intro i hi
    change test S q x y i
    induction i with
    | zero => exact hy
    | succ i ih =>
      obtain ⟨z,hz,hu⟩ := (adjacent_votes i).mp (h i (by omega))
      rwa [(ih (by omega)).unique hz]
  rintro ⟨y,hy⟩ i hi
  exact (adjacent_votes i).mpr ⟨y,hy i (by omega),hy (i+1) (by omega)⟩

def lost (S : Finset Point) (q : ℕ → Point) (i : ℕ) :=
  S.filter fun x => ¬ confirms S q x i

theorem loss_union :
    S \ active S q = (range 8).biUnion (lost S q) := by
  ext x
  simp only [mem_sdiff,active,mem_filter,mem_biUnion,mem_range,lost,← raw_iff]
  by_cases hx : x ∈ S <;> simp [hx]

theorem raw_bound (hs : Seed S p D) (hU : Grown S (D.region p) U)
    (hq : Set.InjOn q ↑(range 10)) (h : ∀ i, i < 10 → q i ∈ U) :
    S.card ≤ (hull S (D.region p)).card + 3 * ∑ i ∈ range 8, (lost S q i).card := by
  have hb := missing_bound hs hU hq h
  rw [← card_sdiff_of_subset (show active S q ⊆ S from filter_subset _ _),loss_union] at hb
  exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_biUnion_le) _)

#print axioms raw_iff
#print axioms raw_bound
end Orchard.RealRows.Gluing
