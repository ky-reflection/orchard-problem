import research.translation.CommonStep
import Mathlib.Tactic.Linarith

/-!
One approximate translation. A successful test at (a,p) certifies *both*
endpoints on a common cubic for the whole row a. This gives a quadratic
bound for the number of failed tests, even across disjoint anchor windows.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.CommonStep
namespace Transport

variable {S : Finset Point} {q : ℕ → Point} {P : Finset Point}

def exceptions (S : Finset Point) := (highPoints S).card + (richPoints S).card

theorem row_label (hq : Set.InjOn q ↑(range 10))
    (hc : ∃ j < 10, q j ∉ richPoints S)
    (hp : ∀ p ∈ P, Centre S q p) (hn : exceptions S < P.card) :
    ∃ A : Label S 0, q 0 ∈ A.val ∧ P ⊆ A.val := by
  obtain ⟨j,hj,clean⟩ := hc
  obtain ⟨F,hf,hl,hz,hw⟩ := rigidity hq hj clean (by
    intro W h
    apply lt_of_lt_of_le hn
    apply card_le_card
    intro p h'
    obtain ⟨u,v,w,a,b,c⟩ := hp p h'
    exact h u p v w a b c)
  obtain ⟨p,hp'⟩ := card_pos.mp (Nat.zero_lt_of_lt hn)
  obtain ⟨u,v,w,a,b,c⟩ := hp p hp'
  refine ⟨index (S := S) (d := 0) (F := F) ⟨hf,hl,Nat.zero_le _⟩,
    (on_curve_pair hq hf hl hz a b c).2,?_⟩
  intro x hx
  obtain ⟨u',v',w',a',b',c'⟩ := hp x hx
  exact hw u' x v' w' a' b' c'

def Certified (S : Finset Point) (R : Point → Finset Point) :=
  ∀ a ∈ S, exceptions S < (R a).card →
    ∃ A : Label S 0, a ∈ A.val ∧ R a ⊆ A.val

private theorem outside (A : Label S 0) {R : Point → Finset Point} (hc : Certified S R)
    {a : Point} (ha : a ∈ S) (ho : a ∉ A.val) :
    (R a).card ≤ max (exceptions S) (S.card - A.val.card + 9) := by
  by_cases h : exceptions S < (R a).card
  · obtain ⟨B,hb,hr⟩ := hc a ha h
    have hne : A ≠ B := by rintro rfl; exact ho hb
    have hi := inter_card_le hne
    have hu := card_le_card (union_subset (RealRows.subset A) (RealRows.subset B))
    have := card_union_add_card_inter A.val B.val
    have := card_le_card hr
    omega
  omega

-- A large total forces a single support with fewer than k smooth omissions.
theorem concentrate {R : Point → Finset Point} (hc : Certified S R) {k : ℕ}
    (hs : 2*k + 9 ≤ S.card) (hb : exceptions S ≤ k+9)
    (ht : (S.card-k)^2 + k*(k+9) < ∑ a ∈ S, (R a).card) :
    ∃ A : Label S 0, S.card < A.val.card + k := by
  let n := S.card
  have hk : k ≤ n := by unfold n; omega
  have mid : n+9 < 2*largest S 0 := by
    by_contra! h
    have hrow (a : Point) (ha : a ∈ S) : 2*(R a).card ≤ n+9 := by
      by_cases he : exceptions S < (R a).card
      · obtain ⟨A,_,hra⟩ := hc a ha he
        have := (card_le_card hra).trans (le_largest A)
        omega
      unfold n
      omega
    have hsum := sum_le_sum hrow
    rw [← mul_sum,sum_const,smul_eq_mul] at hsum
    have he : n-k+k = n := Nat.sub_add_cancel hk
    have hd : 2*k+9 ≤ n := hs
    have hh : n*n+9*n ≤ 2*((n-k)^2+k*(k+9)) := by
      nlinarith [Nat.mul_le_mul_left (n-k-k) hd, Nat.sub_add_cancel (show k ≤ n-k by omega)]
    unfold n at *
    nlinarith
  have hn : (labels S 0).Nonempty := by
    by_contra h
    rw [largest_empty (not_nonempty_iff_eq_empty.mp h)] at mid
    omega
  obtain ⟨A,ha⟩ := largest_attained hn
  refine ⟨A,?_⟩
  by_contra! h
  let m := A.val.card
  let t := n-m
  have hm : n+9 < 2*m := by unfold m; omega
  have ht' : k ≤ t := by unfold t m n; omega
  have ht'' : m+t = n := by unfold t; exact Nat.add_sub_of_le (card_le_card (RealRows.subset A))
  have hin (a : Point) (hx : a ∈ A.val) : (R a).card ≤ m := by
    by_cases he : exceptions S < (R a).card
    · obtain ⟨B,_,hr⟩ := hc a (RealRows.subset A hx) he
      have := (card_le_card hr).trans (le_largest B)
      unfold m
      omega
    omega
  have hout (a : Point) (hx : a ∈ S \ A.val) : (R a).card ≤ t+9 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have hh := outside A hc h₁ h₂
    exact hh.trans (max_le (by omega) le_rfl)
  have hi := sum_le_sum hin
  have ho := sum_le_sum hout
  rw [sum_const,smul_eq_mul] at hi ho
  rw [card_sdiff_of_subset (RealRows.subset A)] at ho
  rw [← sum_sdiff (RealRows.subset A)] at ht
  change _ ≤ m * m at hi
  change _ ≤ t * (t+9) at ho
  have hgap : m*m + t*(t+9) ≤ (n-k)^2 + k*(k+9) := by
    have he : n-k+k = n := Nat.sub_add_cancel hk
    have h₀ : (n-k)+k=m+t := he.trans ht''.symm
    nlinarith [Nat.mul_le_mul_left (t-k) (show 2*k+9 ≤ 2*m by omega),
      Nat.sub_add_cancel ht', congrArg (fun x : ℕ => x^2) h₀]
  unfold n at hgap
  omega

variable (S) (T : Equiv.Perm Point)

def chain (a : Point) (i : ℕ) := (⇑T)^[i] a
def walk (p : Point) (j : ℕ) := (⇑T.symm)^[j] (T p)

def eligible (a : Point) : Prop :=
  Set.InjOn (chain T a) ↑(range 10) ∧ ∃ j < 10, chain T a j ∉ richPoints S

def skipped := S.filter fun a => ¬eligible S T a

-- Only disagreement where both products exist. A hole is paid separately.
def errors := (S ×ˢ S).filter fun z => ∃ u v,
    Regular S z.2 z.1 u ∧ Regular S (T.symm z.2) (T z.1) v ∧ u ≠ v

def holes := defectPairs S ∪ S.diag

theorem holes_bound : (holes S).card ≤ S.card + 2 * defects S := by
  have := card_union_le (defectPairs S) S.diag
  rw [diag_card,card_defectPairs,add_comm (2*defects S)] at this
  exact this

private theorem exists_third {x y : Point} (hx : x ∈ S) (hy : y ∈ S)
    (h : (x,y) ∉ holes S) : ∃ t, Regular S y x t := by
  have he : x ≠ y := by
    rintro rfl
    exact h (mem_union_right _ (mem_diag.mpr ⟨hx,rfl⟩))
  have ht : (pointsOn S (line x y)).card = 3 := by
    by_contra hn
    exact h (mem_union_left _ (mem_defectPairs.mpr ⟨hx,hy,he,hn⟩))
  obtain ⟨t,g⟩ := Regular.third hx hy he ht
  exact ⟨t,g.swap⟩

def starts := range 9 ×ˢ range 3
def cells := starts ∪ starts.image (fun z => (z.1+1,z.2+1))

theorem card_starts : starts.card = 27 := by decide +kernel
theorem card_cells : cells.card = 38 := by decide +kernel

def sample (k : ℕ × ℕ) (z : Point × Point) :=
  (chain T z.1 k.1, walk T z.2 k.2)

private theorem sample_inj (k : ℕ × ℕ) : Function.Injective (sample T k) := by
  intro x y h
  exact Prod.ext (T.injective.iterate k.1 (congrArg Prod.fst h))
    (T.injective (T.symm.injective.iterate k.2 (congrArg Prod.snd h)))

def affected (I : Finset (ℕ × ℕ)) (E : Finset (Point × Point)) :=
  I.biUnion fun k => (S ×ˢ S).filter fun z => sample T k z ∈ E

theorem affected_bound (I : Finset (ℕ × ℕ)) (E : Finset (Point × Point)) :
    (affected S T I E).card ≤ I.card * E.card := by
  apply card_biUnion_le_card_mul
  intro k _
  exact card_le_card_of_injOn (sample T k) (fun _ h => (mem_filter.mp h).2)
    (sample_inj T k).injOn

def bad := (skipped S T ×ˢ S) ∪ affected S T cells (holes S) ∪ affected S T starts (errors S T)

def bill := (skipped S T).card*S.card + 38*(S.card + 2*defects S) + 27*(errors S T).card

theorem bad_bound : (bad S T).card ≤ bill S T := by
  have h := affected_bound S T cells (holes S)
  have g := affected_bound S T starts (errors S T)
  rw [card_cells] at h
  rw [card_starts] at g
  unfold bad bill
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans ?_) g
  rw [card_product]
  exact Nat.add_le_add_left (h.trans (Nat.mul_le_mul_left 38 (holes_bound S))) _

def Preserves : Prop :=
  (∀ a ∈ S, T a ∈ S) ∧ (∀ a ∈ S, T.symm a ∈ S)

set_option maxRecDepth 4000 in
theorem read (ht : Preserves S T) {a p : Point} (ha : a ∈ S) (hp : p ∈ S)
    (hg : (a,p) ∉ bad S T) :
    eligible S T a ∧ Centre S (chain T a) p := by
  have hgood : eligible S T a := by
    by_contra h
    exact hg (mem_union_left _ (mem_union_left _
      (mem_product.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hp⟩)))
  have hm : (a,p) ∈ S ×ˢ S := mem_product.mpr ⟨ha,hp⟩
  have hq (i : ℕ) : chain T a i ∈ S := by
    induction i with
    | zero => exact ha
    | succ i ih => simpa only [chain,Function.iterate_succ_apply'] using ht.1 _ ih
  have hx (j : ℕ) : walk T p j ∈ S := by
    induction j with
    | zero => exact ht.1 _ hp
    | succ j ih =>
      simpa only [walk,Function.iterate_succ_apply'] using ht.2 _ ih
  have hc (k : ℕ × ℕ) (hk : k ∈ cells) :
      ∃ t, Regular S (walk T p k.2) (chain T a k.1) t := by
    apply exists_third S (hq _) (hx _)
    intro h
    apply hg
    apply mem_union_left
    apply mem_union_right
    unfold affected
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hm,h⟩⟩
  have arrow (j : ℕ) (hj : j < 3) :
      Arrow S (chain T a) (walk T p j) (walk T p (j+1)) := by
    intro i hi
    have hk : (i,j) ∈ starts := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hj⟩
    obtain ⟨u,hu⟩ := hc (i,j) (mem_union_left _ hk)
    obtain ⟨v,hv⟩ := hc (i+1,j+1) (mem_union_right _ (mem_image.mpr ⟨(i,j),hk,rfl⟩))
    have he : u = v := by
      by_contra h
      apply hg
      apply mem_union_right
      refine mem_biUnion.mpr ⟨(i,j),hk,mem_filter.mpr ⟨hm,mem_filter.mpr
        ⟨mem_product.mpr ⟨hq i,hx j⟩,u,v,hu,?_,h⟩⟩⟩
      simpa only [sample,chain,walk,Function.iterate_succ_apply'] using hv
    exact ⟨u,hu,he.symm ▸ hv⟩
  have e : walk T p 1 = p := T.symm_apply_apply p
  have h₀ := arrow 0 (by decide)
  have h₁ := arrow 1 (by decide)
  rw [show 0+1 = 1 from rfl,e] at h₀
  rw [e] at h₁
  exact ⟨hgood,walk T p 0,walk T p 2,walk T p 3,
    h₀,h₁,arrow 2 (by decide)⟩

def row (a : Point) := S.filter fun p => (a,p) ∉ bad S T

theorem certify (ht : Preserves S T) : Certified S (row S T) := by
  intro a ha hb
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_lt_of_lt hb)
  obtain ⟨hp',hg⟩ := mem_filter.mp hp
  have ⟨hq,hc⟩ := (read S T ht ha hp' hg).1
  exact row_label hq hc (fun _ h => (read S T ht ha (mem_filter.mp h).1 (mem_filter.mp h).2).2) hb

theorem audit :
    S.card^2 ≤ (∑ a ∈ S, (row S T a).card) + (bad S T).card := by
  have h : ((S ×ˢ S) \ bad S T).card = ∑ a ∈ S, (row S T a).card := by
    have he : (S ×ˢ S) \ bad S T = (S ×ˢ S).filter (fun z => z ∉ bad S T) := by
      ext x
      simp only [mem_sdiff,mem_filter]
    rw [he,card_filter, sum_product]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  have h₁ := card_sdiff_add_card_inter (S ×ˢ S) (bad S T)
  have h₂ := card_le_card (inter_subset_right (s₁ := S ×ˢ S) (s₂ := bad S T))
  rw [h,card_product] at h₁
  rw [sq]
  omega

theorem exact_stability (ht : Preserves S T) {k : ℕ} (hs : 2*k + 9 ≤ S.card)
    (hb : exceptions S ≤ k + 9)
    (he : (bad S T).card + (S.card-k)^2 + k*(k+9) < S.card^2) :
    ∃ A : Label S 0, S.card < A.val.card + k := by
  apply concentrate (certify S T ht) hs hb
  have := audit S T
  omega

theorem exact_upper (ht : Preserves S T) {k : ℕ} (hs : 2*k + 9 ≤ S.card)
    (hb : exceptions S ≤ k + 9)
    (hm : k+69 ≤ S.card) (hk : 5*k+9 ≤ S.card)
    (he : (bad S T).card + (S.card-k)^2 + k*(k+9) < S.card^2) :
    triples S ≤ formula S.card := by
  obtain ⟨A,hA⟩ := exact_stability S T ht hs hb he
  have hf := spec A
  rw [← hf.2] at hA
  apply Orchard.quarter_cubic_upper hf.1.1 hf.1.2.1 (by omega)
  rw [card_sdiff_of_subset (smoothSet_subset S _)]
  omega

theorem stability (ht : Preserves S T) {k : ℕ} (hs : 2*k + 9 ≤ S.card)
    (hb : exceptions S ≤ k + 9)
    (he : bill S T + (S.card-k)^2 + k*(k+9) < S.card^2) :
    ∃ A : Label S 0, S.card < A.val.card + k := by
  apply exact_stability S T ht hs hb
  have := bad_bound S T
  omega

theorem upper (ht : Preserves S T) {k : ℕ} (hs : 2*k + 9 ≤ S.card)
    (hb : exceptions S ≤ k + 9)
    (hm : k+69 ≤ S.card) (hk : 5*k+9 ≤ S.card)
    (he : bill S T + (S.card-k)^2 + k*(k+9) < S.card^2) :
    triples S ≤ formula S.card := by
  apply exact_upper S T ht hs hb hm hk
  have := bad_bound S T
  omega

-- A quantitative obstruction to every approximate symmetry in a violation.
theorem barrier (ht : Preserves S T) (hv : Violates S) {k : ℕ}
    (hb : exceptions S ≤ k + 9) (hm : k+69 ≤ S.card) (hk : 5*k+9 ≤ S.card) :
    2*k*S.card ≤ (skipped S T).card*S.card + 27*(errors S T).card +
      38*(3*S.card-8) + 2*k*k + 9*k := by
  have hd : S.card + 2*defects S ≤ 3*S.card-8 := by have := hv.budget; omega
  have h : S.card^2 ≤ bill S T + (S.card-k)^2 + k*(k+9) := by
    by_contra! he
    exact Nat.not_le_of_lt hv (upper S T ht (by omega) hb hm hk he)
  unfold bill at h
  have he := Nat.sub_add_cancel (show k ≤ S.card by omega)
  nlinarith [congrArg (fun x : ℕ => x^2) he, congrArg (fun x : ℕ => x*k) he]

#print axioms concentrate
#print axioms exact_stability
#print axioms exact_upper
#print axioms barrier
#print axioms stability
#print axioms upper
section GroupDistance
variable {G : Type*} [AddCommGroup G] (g : Point → G) (κ : G)

-- Count exact triples violating the proposed group law, once per line.
def foreign := (tripleLines S).filter fun l => ∃ a b c,
  Regular S a b c ∧ line a b = l ∧ g a + g b + g c ≠ κ

theorem foreign_count :
    (linePairs S (foreign S g κ)).card = (foreign S g κ).card * 6 := by
  have hf {l : Set Point} (h : l ∈ foreign S g κ) :=
    mem_tripleLines.mp (mem_filter.mp h).1
  rw [card_linePairs S (fun _ h => (hf h).1)]
  calc
    _ = ∑ _ ∈ foreign S g κ, (6 : ℕ) := by
      apply sum_congr rfl
      intro l hl
      rw [(hf hl).2]
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem agrees {x y z : Point} (hr : Regular S y x z)
    (he : (x,y) ∉ linePairs S (foreign S g κ)) : g x + g y + g z = κ := by
  by_contra hn
  exact he (mem_linePairs.mpr ⟨hr.q_mem,hr.p_mem,hr.pq.symm,
    mem_filter.mpr ⟨mem_tripleLines.mpr ⟨hr.swap.isLine,hr.swap.card⟩,
      x,y,z,hr.swap,rfl,hn⟩⟩)

set_option maxRecDepth 4000 in
theorem group_cost (ht : Preserves S T) (hi : Set.InjOn g ↑S)
    {δ : G} (hd : ∀ x ∈ S, g (T x) = g x + δ) :
    (bad S T).card ≤ (skipped S T).card*S.card +
      38*(S.card + 2*defects S + 6*(foreign S g κ).card) := by
  let E := linePairs S (foreign S g κ)
  have hcov : bad S T ⊆ (skipped S T ×ˢ S) ∪ affected S T cells (holes S) ∪
      affected S T cells E := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact mem_union_left _ h
    apply mem_union_right
    unfold affected at h ⊢
    obtain ⟨ij,hij,hz⟩ := mem_biUnion.mp h
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hs,u,v,hu,hv,hne⟩ := mem_filter.mp he
    have ho : sample T ij z ∈ E ∨
        (T (sample T ij z).1,T.symm (sample T ij z).2) ∈ E := by
      by_contra! h
      have e₀ := agrees S g κ hu h.1
      have e₁ := agrees S g κ hv h.2
      have eq (x y : Point) (hx : x ∈ S) (hy : y ∈ S) :
          g (T x) + g (T.symm y) = g x + g y := by
        have hh := hd _ (ht.2 y hy)
        rw [T.apply_symm_apply] at hh
        rw [hd x hx,add_assoc,add_comm δ,← hh]
      rw [eq _ _ (mem_product.mp hs).1 (mem_product.mp hs).2] at e₁
      exact hne (hi hu.r_mem hv.r_mem (add_left_cancel (e₀.trans e₁.symm)))
    rcases ho with h₀ | h₁
    · exact mem_biUnion.mpr ⟨ij,mem_union_left _ hij,mem_filter.mpr ⟨hm,h₀⟩⟩
    refine mem_biUnion.mpr ⟨(ij.1+1,ij.2+1),
      mem_union_right _ (mem_image.mpr ⟨ij,hij,rfl⟩),mem_filter.mpr ⟨hm,?_⟩⟩
    simpa only [sample,chain,walk,Function.iterate_succ_apply'] using h₁
  have h₁ := affected_bound S T cells (holes S)
  have h₂ := affected_bound S T cells E
  rw [card_cells] at h₁
  unfold E at h₂
  rw [card_cells,foreign_count] at h₂
  have h₃ := (card_le_card hcov).trans (card_union_le _ _)
  have h₄ := card_union_le (skipped S T ×ˢ S) (affected S T cells (holes S))
  rw [card_product] at h₄
  unfold E at h₃
  have := holes_bound S
  omega

theorem distance (ht : Preserves S T) (hi : Set.InjOn g ↑S)
    {δ : G} (hd : ∀ x ∈ S, g (T x) = g x + δ)
    (hv : Violates S) {k : ℕ} (hb : exceptions S ≤ k + 9)
    (hm : k+69 ≤ S.card) (hk : 5*k+9 ≤ S.card) :
    2*k*S.card ≤ (skipped S T).card*S.card +
      38*(3*S.card-8 + 6*(foreign S g κ).card) + 2*k*k + 9*k := by
  have h₁ := group_cost S T g κ ht hi hd
  have hd' : S.card + 2*defects S ≤ 3*S.card-8 := by have := hv.budget; omega
  have h : S.card^2 ≤ (bad S T).card + (S.card-k)^2 + k*(k+9) := by
    by_contra! he
    exact Nat.not_le_of_lt hv (exact_upper S T ht (by omega) hb hm hk he)
  have he := Nat.sub_add_cancel (show k ≤ S.card by omega)
  nlinarith [congrArg (fun x : ℕ => x^2) he, congrArg (fun x : ℕ => x*k) he]

-- Concrete implications at the motivating size. No instance enumeration.
theorem obstruction_500 (ht : Preserves S T) (hv : Violates S)
    (hn : S.card = 500) (hb : exceptions S ≤ 107) (hs : (skipped S T).card = 0) :
    786 ≤ (errors S T).card := by
  have h := barrier S T ht hv (k := 98) (by omega) (by omega) (by omega)
  rw [hn,hs] at h
  omega

theorem distance_500 (ht : Preserves S T) (hi : Set.InjOn g ↑S)
    {δ : G} (hd : ∀ x ∈ S, g (T x) = g x + δ)
    (hv : Violates S) (hn : S.card = 500) (hb : exceptions S ≤ 107)
    (hs : (skipped S T).card = 0) :
    94 ≤ (foreign S g κ).card := by
  have h := distance S T g κ ht hi hd hv (k := 98) (by omega) (by omega) (by omega)
  rw [hn,hs] at h
  omega

#print axioms obstruction_500
#print axioms distance_500
#print axioms group_cost
#print axioms distance
end GroupDistance
end Transport
end Orchard.RealRows.CommonStep
