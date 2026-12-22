import research.translation.VotePool

/-!
Absorb a chain of three external arrows. All intermediate points in
the input tests are allowed to be outside the current closure.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Gluing
open CommonStep (Arrow make_run)
variable {S U : Finset Point} {a b u p v w : Point} {D : Run} {q : ℕ → Point}

theorem absorb (hs : Seed S a D) (hU : Grown S (D.region a) U)
    (hq : Set.InjOn q ↑(range 10)) (h : ∀ i, i < 10 → q i ∈ U)
    (e₀ : Arrow S q u p) (e₁ : Arrow S q p v) (e₂ : Arrow S q v w) :
    let H := hull S (D.region a)
    Parallel S H (q 1) (q 0) u p ∧ Parallel S H (q 1) (q 0) p v ∧
      Parallel S H (q 1) (q 0) v w := by
  obtain ⟨r,hr⟩ := make_run hq e₀ e₁ e₂
  let d := Run.mk 10 q r v u
  change d.Valid S p at hr
  have hs' : (range 10).image q ⊆ U ∩ d.region p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨h i (mem_range.mp hi),mem_union_left _ (Run.q_mem (mem_range.mp hi))⟩
  have hn := card_le_card hs'
  rw [card_image_of_injOn hq,card_range] at hn
  let H := hull S (D.region a)
  have sub : d.region p ⊆ H := subset_union_right.trans (within hs (hU.patch hr hn))
  have hq' (i : ℕ) (hi : i < 10) : q i ∈ H := within hs hU (h i hi)
  have hr' (i : ℕ) (hi : i < 10) : r i ∈ H := sub (mem_union_left _ (Run.r_mem hi))
  have hp : p ∈ H := sub (mem_union_right _ (by simp [Run.rows]))
  have hu : u ∈ H := sub (mem_union_right _ (by simp [Run.rows,d]))
  have hv : v ∈ H := sub (mem_union_right _ (by simp [Run.rows,d]))
  have main (i : ℕ) (hi : i < 10) : Regular S p (q i) (r i) := hr.central i hi
  have side (i : ℕ) (hi : i+1 < 10) : Regular S v (q (i+1)) (r i) := hr.plus i hi
  have outer (i : ℕ) (hi : i+2 < 10) : Regular S w (q (i+2)) (r i) := by
    obtain ⟨t,h₁,h₂⟩ := e₂ (i+1) hi
    rwa [(side i (by omega)).unique h₁]
  have eq : Parallel S H v p (q 2) (q 3) :=
    .bridge hv hp (hq' 2 (by decide)) (hq' 3 (by decide)) (hr' 2 (by decide))
      (side 2 (by decide)) (main 2 (by decide))
  have eq' : Parallel S H v p (r 1) (r 0) :=
    .bridge hv hp (hr' 1 (by decide)) (hr' 0 (by decide)) (hq' 1 (by decide))
      (side 0 (by decide)).swap_last (main 1 (by decide)).swap_last
  have hj : Join S H w :=
    ⟨q 2,q 3,r 1,r 0,eq.symm.trans eq',(outer 0 (by decide)).swap.swap_last,
      (outer 1 (by decide)).swap.swap_last,hr.q_ne (i := 2) (j := 3)
        (show 2 < 10 by decide) (show 3 < 10 by decide) (by decide),
      hr.qr_ne (i := 2) (j := 1) (show 2 < 10 by decide) (show 1 < 10 by decide)⟩
  have hg : Grown S (D.region a) (insert w H) := by
    apply (terminal hs).step (subset_insert _ _)
    intro x hx hn'
    obtain rfl := (mem_insert.mp hx).resolve_right hn'
    exact hj
  have hw : w ∈ H := within hs hg (mem_insert_self _ _)
  have h₀ : Parallel S H u p (q 1) (q 0) :=
    .bridge hu hp (hq' 1 (by decide)) (hq' 0 (by decide)) (hr' 1 (by decide))
      (hr.minus 0 (show 0+1 < 10 by decide)).swap_last (main 1 (by decide))
  have h₁ : Parallel S H p v (q 1) (q 0) :=
    .bridge hp hv (hq' 1 (by decide)) (hq' 0 (by decide)) (hr' 0 (by decide))
      (main 0 (by decide)) (side 0 (by decide))
  have h₂ : Parallel S H p v (q 2) (q 1) :=
    .bridge hp hv (hq' 2 (by decide)) (hq' 1 (by decide)) (hr' 1 (by decide))
      (main 1 (by decide)) (side 1 (by decide))
  have h₃ : Parallel S H v w (q 2) (q 1) :=
    .bridge hv hw (hq' 2 (by decide)) (hq' 1 (by decide)) (hr' 0 (by decide))
      (side 0 (by decide)) (outer 0 (by decide))
  exact ⟨h₀.symm,h₁.symm,h₁.symm.trans (h₂.trans h₃.symm)⟩

#print axioms absorb
-- Each window can discover its own partial map. No candidate global
-- permutation is supplied when applying this inequality.
def active (S : Finset Point) (q : ℕ → Point) :=
  S.filter fun x => ∃ y, Arrow S q x y

theorem missing_bound (hs : Seed S a D) (hU : Grown S (D.region a) U)
    (hq : Set.InjOn q ↑(range 10)) (h : ∀ i, i < 10 → q i ∈ U) :
    S.card ≤ (hull S (D.region a)).card + 3 * (S.card - (active S q).card) := by
  have ex : ∀ x ∈ active S q, ∃ y, Arrow S q x y := fun _ hx => (mem_filter.mp hx).2
  choose! f hf using ex
  have hb := CommonStep.count (W := hull S (D.region a)) hf
    (fun _ _ _ _ i j k => (absorb hs hU hq h i j k).2.1.ends.2.2.1)
  omega

-- Different windows can be used for the three arrows if each loses
-- few enough votes. Only the first reversed anchor step must be linked.
variable {ι : Type*} {I : Finset ι} {Q : ι → ℕ → Point}
def misses (S : Finset Point) (I : Finset ι) (Q : ι → ℕ → Point) (x y : Point) :=
  I.filter fun i => ¬ Arrow S (Q i) x y

theorem joint (hs : Seed S a D) (hU : Grown S (D.region a) U)
    (hq : ∀ i ∈ I, Set.InjOn (Q i) ↑(range 10))
    (h : ∀ i ∈ I, ∀ j, j < 10 → Q i j ∈ U)
    {c : Point} (hl : ∀ i ∈ I, Parallel S U b c (Q i 1) (Q i 0))
    (hn : (misses S I Q u p).card + (misses S I Q p v).card +
      (misses S I Q v w).card < I.card) :
    let H := hull S (D.region a)
    Parallel S H b c u p ∧ Parallel S H b c p v ∧ Parallel S H b c v w := by
  let J := misses S I Q u p ∪ misses S I Q p v ∪ misses S I Q v w
  have hj : J.card < I.card :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) hn
  obtain ⟨i,hi,hm⟩ := not_subset.mp (mt card_le_card (not_le.mpr hj))
  simp only [J,mem_union,misses,mem_filter,hi,true_and,not_or,not_not] at hm
  obtain ⟨f,g,k⟩ := absorb hs hU (hq i hi) (h i hi) hm.1.1 hm.1.2 hm.2
  have t := (hl i hi).mono (within hs hU)
  exact ⟨t.trans f,t.trans g,t.trans k⟩

#print axioms joint
#print axioms missing_bound

end Orchard.RealRows.Gluing
