import research.translation.SparseGrid
import Mathlib.Basic.Real.Basic

/-! The relation lists all permutations of each selected triple. We count
ordered missing pairs, excluding the diagonal. No normalization is needed. -/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.Additive

structure Packing (R : ℝ → ℝ → ℝ → Prop) : Prop where
  swap : ∀ {x y z}, R x y z → R y x z
  flip : ∀ {x y z}, R x y z → R x z y
  unique : ∀ {x y z w}, R x y z → R x y w → z = w
  add : ∀ {x y z}, R x y z → x+y=z ∨ x+z=y ∨ y+z=x

variable {R : ℝ → ℝ → ℝ → Prop} {A : Finset ℝ} {x y z : ℝ}

def miss (R : ℝ → ℝ → ℝ → Prop) (A : Finset ℝ) (x : ℝ) :=
  A.filter fun y => x ≠ y ∧ ¬ ∃ z ∈ A, R x y z

def holes (R : ℝ → ℝ → ℝ → Prop) (A : Finset ℝ) := ∑ x ∈ A, (miss R A x).card

private theorem inject (h : Packing R) (x : ℝ) (X Y : Finset ℝ)
    (f : ∀ y ∈ X, ∃ z ∈ Y, R x y z) : X.card ≤ Y.card := by
  choose g hg hr using f
  apply card_le_card_of_injective (f := fun y : X => (⟨g y y.2,hg y y.2⟩ : Y))
  intro a b hab
  have he : g a a.2 = g b b.2 := congrArg Subtype.val hab
  have ha := h.flip (hr a a.2)
  rw [he] at ha
  exact Subtype.ext (h.unique ha (h.flip (hr b b.2)))

def Dense (R : ℝ → ℝ → ℝ → Prop) (A : Finset ℝ) (u : ℕ) : Prop :=
  ∀ x ∈ A, ∀ X : Finset ℝ, X ⊆ A → ∀ Y : Finset ℝ,
    (∀ y ∈ X, ∀ z ∈ A, R x y z → z ∈ Y) → X.card ≤ Y.card + u

private theorem prune (h : Packing R) (hn : 200 ≤ A.card)
    (he : 50000 * holes R A ≤ A.card^2) :
    ∃ B ⊆ A, ∃ u, 190 ≤ B.card ∧ 80*u ≤ B.card ∧ Dense R B u := by
  let B := A.filter fun x => 200 * (miss R A x).card ≤ A.card
  have sub : B ⊆ A := filter_subset _ _
  have loss : 250 * (A \ B).card ≤ A.card := by
    have ha : ∑ _x ∈ A \ B, A.card ≤ ∑ x ∈ A \ B, 200 * (miss R A x).card := by
      refine sum_le_sum fun x hx => ?_
      have t := mem_sdiff.mp hx
      exact le_of_not_ge fun bad => t.2 (mem_filter.mpr ⟨t.1,bad⟩)
    rw [sum_const, smul_eq_mul, ← mul_sum] at ha
    have hb : ∑ x ∈ A \ B, (miss R A x).card ≤ holes R A :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
    by_contra! bad
    nlinarith only [ha,hb,he,Nat.mul_lt_mul_of_pos_right bad (show 0 < A.card by omega)]
  have hc := card_sdiff_add_card_eq_card sub
  refine ⟨B,sub,A.card / 200 + (A \ B).card + 1,by omega,?_,?_⟩
  · -- Account for the diagonal separately.
    by_cases ha : 300 ≤ A.card
    · omega
    by_cases hb : 250 ≤ A.card <;> omega
  intro x hx X hX Y hy
  let M := insert x (miss R A x)
  have hm : M.card ≤ A.card/200 + 1 := by
    have := (mem_filter.mp hx).2
    have := card_insert_le x (miss R A x)
    unfold M
    omega
  have hc' : (X \ M).card ≤ (Y ∪ (A \ B)).card := by
    apply inject h x
    intro y hyy
    obtain ⟨hyx,hyn⟩ := mem_sdiff.mp hyy
    have hp : ∃ z ∈ A, R x y z := by
      by_contra hp
      exact hyn (mem_insert_of_mem (mem_filter.mpr
        ⟨sub (hX hyx),fun e => hyn (mem_insert.mpr (Or.inl e.symm)),hp⟩))
    obtain ⟨z,hz,hr⟩ := hp
    refine ⟨z,mem_union.mpr ?_,hr⟩
    by_cases hb : z ∈ B
    · exact Or.inl (hy y hyx z hb hr)
    · exact Or.inr (mem_sdiff.mpr ⟨hz,hb⟩)
  have hu := card_union_le Y (A \ B)
  have hi := card_sdiff_add_card_inter X M
  have hj := card_le_card (inter_subset_right (s₁ := X) (s₂ := M))
  omega

private theorem top (L : Finset ℝ) (k : ℕ) (hk : k ≤ L.card) :
    ∃ U ⊆ L, U.card = k ∧ ∀ x ∈ U, ∀ y ∈ L, x < y → y ∈ U := by
  induction k generalizing L with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ k ih =>
    have hn := card_pos.mp (show 0 < L.card by omega)
    let a := L.max' hn
    have ha : a ∈ L := max'_mem L hn
    obtain ⟨U,hs,hc,hu⟩ := ih (L.erase a) (by rw [card_erase_of_mem ha]; omega)
    have na : a ∉ U := fun h => (mem_erase.mp (hs h)).1 rfl
    refine ⟨insert a U,insert_subset ha (hs.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem na,hc],?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|h
    · exact False.elim ((not_lt_of_ge (le_max' L y hy)) hxy)
    by_cases e : y = a
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (hu x h y (mem_erase.mpr ⟨e,hy⟩) hxy)

private theorem ranks (U : Finset ℝ) :
    2 * (∑ t ∈ U, (U.filter fun r => t < r).card) ≤ U.card * U.card := by
  let E := fun t r : ℝ => t < r
  rw [← Grid.rowCount U U E, two_mul]
  conv => lhs; rhs; rw [Grid.transpose]
  unfold Grid.mass
  rw [← sum_add_distrib]
  apply sum_le_card_nsmul
  intro i _
  rw [← sum_add_distrib]
  rw [← Nat.mul_one U.card]
  apply sum_le_card_nsmul
  intro j _
  unfold E
  split_ifs <;> first | omega | linarith

private theorem contradictionCore (H L : Finset ℝ) (u : ℕ) (E : ℝ → ℝ → Prop)
    (hs : 40 ≤ H.card) (hu : 18*u ≤ H.card)
    (he : H.card ≤ L.card + u) (hl : L.card ≤ H.card + u)
    (lower : ∀ x ∈ H, H.card ≤ (L.filter (E x)).card + u)
    (upper : ∀ t ∈ L, (H.filter fun x => E x t).card ≤
      2*((L.filter fun r => t < r).card + (u+1))) : False := by
  obtain ⟨U,hU,hk,ht⟩ := top L (H.card / 2) (by omega)
  have lb := sum_le_sum lower
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,
    ← Grid.rowCount, Grid.transpose,Grid.rowCount] at lb
  let f := fun t => (H.filter fun x => E x t).card
  have hi : ∑ t ∈ U, f t ≤ ∑ t ∈ U, 2*((U.filter fun r => t < r).card + (u+1)) := by
    refine sum_le_sum fun t ht' => (upper t (hU ht')).trans ?_
    have sub : (L.filter fun r => t < r) ⊆ U.filter fun r => t < r := by
      intro r hr
      obtain ⟨h1,h2⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨ht t ht' r h1 h2,h2⟩
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card sub) _)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hi
  have lo : ∑ t ∈ L \ U, f t ≤ (L \ U).card * H.card :=
    sum_le_card_nsmul _ _ _ (fun _ _ => card_filter_le _ _)
  have part := sum_sdiff hU (f := f)
  have hc := card_sdiff_add_card_eq_card hU
  change H.card * H.card ≤ (∑ t ∈ L, f t) + H.card * u at lb
  have a := Nat.mul_le_mul_right H.card (show (L \ U).card + U.card ≤ H.card + u by omega)
  have b := Nat.mul_le_mul_right U.card (show 2*U.card ≤ H.card by omega)
  have c := Nat.mul_le_mul_right (u+1) (show 2*U.card ≤ H.card by omega)

  have d' := Nat.mul_lt_mul_of_pos_right (show 6*u+2 < U.card by omega) (show 0 < H.card by omega)
  nlinarith only [lb,hi,lo,part,ranks U,a,b,c,d']

private def paid (R : ℝ → ℝ → ℝ → Prop) (H : Finset ℝ) (x t : ℝ) := ∃ y ∈ H, R x t y

private theorem dense_impossible (h : Packing R) (hp : ∀ x ∈ A, 0 < x)
    (hn : 190 ≤ A.card) {u : ℕ} (hu : 80*u ≤ A.card) (hd : Dense R A u) : False := by
  have ha := card_pos.mp (show 0 < A.card by omega)
  let v := A.max' ha
  have hv : v ∈ A := max'_mem _ _
  have pos := hp v hv
  have mx (y) (hy : y ∈ A) : y ≤ v := le_max' A y hy
  let H := A.filter fun x => 3*v < 5*x
  let L := A.filter fun x => 5*x < 2*v
  let M := (A \ H) \ L
  have sh : H ⊆ A := filter_subset _ _
  have sl : L ⊆ A := filter_subset _ _
  have sm : M ⊆ A := sdiff_subset.trans sdiff_subset
  have hl (x) (hx : x ∈ L) : 5*x < 2*v := (mem_filter.mp hx).2
  have hh (x) (hx : x ∈ H) : 3*v < 5*x := (mem_filter.mp hx).2
  have hm (x) (hx : x ∈ M) : 2*v ≤ 5*x ∧ 5*x ≤ 3*v := by
    have ax := sm hx
    simp [M,H,L,ax] at hx
    tauto
  have e1 : H.card ≤ L.card + u := by
    apply hd v hv H sh L
    intro y hy z hz r
    refine mem_filter.mpr ⟨hz,?_⟩
    rcases h.add r with e|e|e <;> linarith [hp y (sh hy),hp z hz,mx y (sh hy),mx z hz,hh y hy]
  have e2 : L.card ≤ H.card + u := by
    apply hd v hv L sl H
    intro y hy z hz r
    refine mem_filter.mpr ⟨hz,?_⟩
    rcases h.add r with e|e|e <;> linarith [hp y (sl hy),hp z hz,mx y (sl hy),mx z hz,hl y hy]
  have em : M.card ≤ (A \ M).card + u := by
    by_cases hem : M.Nonempty
    · obtain ⟨x,hx⟩ := hem
      apply hd x (sm hx) M sm (A \ M)
      intro y hy z hz r
      refine mem_sdiff.mpr ⟨hz,fun hz' => ?_⟩
      rcases h.add r with e|e|e <;> linarith [hm x hx,hm y hy,hm z hz']
    · rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
      omega
  have part : M.card + L.card + H.card = A.card := by
    have s : L ⊆ A \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨sl hx,fun hy => by linarith [hl x hx,hh x hy]⟩
    exact (congrArg (· + H.card) (card_sdiff_add_card_eq_card s)).trans
      (card_sdiff_add_card_eq_card sh)
  have cm := card_sdiff_add_card_eq_card sm
  let E := paid R H
  apply contradictionCore H L u E (by omega) (by omega) e1 e2
  · intro x hx
    apply hd x (sh hx) H sh
    intro y hy t ht r
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,?_⟩,y,hy,h.flip r⟩
    rcases h.add r with e|e|e <;> linarith [hh x hx,hh y hy,mx t ht,mx x (sh hx),mx y (sh hy)]
  intro t ht
  have hnH : H.Nonempty := ⟨v,mem_filter.mpr ⟨hv,by linarith⟩⟩
  let a := H.min' hnH
  have ah : a ∈ H := min'_mem _ _
  have amin (x) (hx : x ∈ H) : a ≤ x := min'_le _ x hx
  let B := H.filter fun x => a+t ≤ x
  have cb : B.card ≤ (L.filter fun r => t < r).card + (u+1) := by
    have c : B.card ≤ (insert t (L.filter fun r => t < r)).card + u := by
      apply hd a (sh ah) B ((filter_subset _ _).trans sh)
      intro y hy z hz r
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have eq : a+z=y := by
        rcases h.add r with e|e|e <;> linarith [hp z hz, hp t (sl ht),hh a ah,hh y hy,mx z hz]
      by_cases en : z = t
      · exact mem_insert.mpr (Or.inl en)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,by linarith [mx y (sh hy),hh a ah]⟩,
        lt_of_le_of_ne (by linarith) (Ne.symm en)⟩)
    have := card_insert_le t (L.filter fun r => t < r)
    omega
  let F := H.filter fun x => E x t
  have cf : (F \ B).card ≤ B.card := by
    apply inject h t
    intro x hx
    obtain ⟨hx,hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hx,y,hy,r⟩ := mem_filter.mp hx
    have he : x < a+t := lt_of_not_ge fun hb => hxb (mem_filter.mpr ⟨hx,hb⟩)
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,h.swap r⟩
    rcases h.add r with e|e|e
    · linarith [amin x hx]
    · linarith [hl t ht,hh x hx,hh y hy]
    · linarith [amin y hy]
  have := card_sdiff_add_card_inter F B
  have := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
  change F.card ≤ _
  omega

/-- For a linear additive triple system on at least 200 positive labels,
more than N²/100000 unordered pairs are uncovered. -/
theorem obstruction (h : Packing R) (hp : ∀ x ∈ A, 0 < x) (hn : 200 ≤ A.card) :
    A.card^2 < 50000 * holes R A := by
  by_contra! he
  obtain ⟨B,sub,u,hn',hu,hd⟩ := prune h hn he
  exact dense_impossible h (fun x hx => hp x (sub hx)) hn' hu hd

#print axioms obstruction
end Orchard.Additive
