import research.translation.CommonStep

/-! Exact extension energy on the original partial third-point relation.
All arithmetic is over naturals. The seed set is a set of ordered triples,
so repeated windows from different seeds count with their full multiplicity. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Phase81
open CommonStep

abbrev Triple := Point × Point × Point

/-- The graph of J_b J_a without completion of undefined entries. -/
def Step (S : Finset Point) (a b x y : Point) : Prop :=
  ∃ t, Regular S x a t ∧ Regular S y b t

variable {S : Finset Point} {a b c x y z : Point} {q : ℕ → Point}

theorem Step.out (h : Step S a b x y) (g : Step S a b x z) : y = z := by
  obtain ⟨t,ht,hy⟩ := h
  obtain ⟨u,hu,hz⟩ := g
  obtain rfl := ht.unique hu
  exact hy.swap.swap_last.unique hz.swap.swap_last

theorem Step.flip (h : Step S a b x y) : Step S x y a b := by
  obtain ⟨t,h₁,h₂⟩ := h
  exact ⟨t,h₁.swap,h₂.swap⟩

theorem Step.rev (h : Step S a b x y) : Step S b a y x := by
  obtain ⟨t,h₁,h₂⟩ := h
  exact ⟨t,h₂,h₁⟩

theorem arrow_out (h : Arrow S q x y) (g : Arrow S q x z) : y = z :=
  Step.out (a := q 0) (b := q 1) (h 0 (by decide)) (g 0 (by decide))

def bucket (S : Finset Point) (t : Triple) :=
  S.filter fun x => ∃ y, Step S t.1 t.2.1 x y ∧ Step S t.2.1 t.2.2 x y

def anchors (q : ℕ → Point) (i : ℕ) : Triple := (q i, q (i+1), q (i+2))

def loss (S : Finset Point) (t : Triple) := S.card - (bucket S t).card

def bill (S : Finset Point) (q : ℕ → Point) :=
  ∑ i ∈ range 8, loss S (anchors q i)

def common (S : Finset Point) (q : ℕ → Point) := S.filter fun x => ∃ y, Arrow S q x y

def centres (S : Finset Point) (q : ℕ → Point) := S.filter (Centre S q)

theorem common_count (S : Finset Point) (q : ℕ → Point) :
    S.card ≤ (centres S q).card + 3 * (S \ common S q).card := by
  have ha (x) (hx : x ∈ common S q) : ∃ y, Arrow S q x y := (mem_filter.mp hx).2
  choose! f hf using ha
  have hc : 3 * (common S q).card ≤ 2 * S.card + (centres S q).card := by
    apply CommonStep.count hf
    intro u p v w hu hp hv
    obtain ⟨_,g,_⟩ := hp 0 (by decide)
    exact mem_filter.mpr ⟨g.p_mem,u,v,w,hu,hp,hv⟩
  have hs : common S q ⊆ S := filter_subset _ _
  rw [card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

/-- Eight adjacent equalities at the same input identify all nine outputs. -/
theorem common_of_all (hx : x ∈ S)
    (h : ∀ i, i < 8 → x ∈ bucket S (anchors q i)) : x ∈ common S q := by
  have pairs (i) (hi : i < 8) :
      ∃ y, Step S (q i) (q (i+1)) x y ∧ Step S (q (i+1)) (q (i+2)) x y :=
    (mem_filter.mp (h i hi)).2
  obtain ⟨y,h₀,_⟩ := pairs 0 (by decide)
  refine mem_filter.mpr ⟨hx,y,?_⟩
  intro i hi
  change Step S (q i) (q (i+1)) x y
  induction i with
  | zero => exact h₀
  | succ i ih =>
    obtain ⟨z,g,k⟩ := pairs i (by omega)
    obtain rfl := g.out (ih (by omega))
    exact k

theorem missing_le_bill (S : Finset Point) (q : ℕ → Point) :
    (S \ common S q).card ≤ bill S q := by
  let B (i : ℕ) := S \ bucket S (anchors q i)
  have sub : S \ common S q ⊆ (range 8).biUnion B := by
    intro x hx
    obtain ⟨m,h⟩ := mem_sdiff.mp hx
    by_contra e
    apply h
    apply common_of_all m
    exact fun i hi => by
      by_contra d
      exact e (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_sdiff.mpr ⟨m,d⟩⟩)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro i _
  have ht : bucket S (anchors q i) ⊆ S := filter_subset _ _
  exact (card_sdiff_of_subset ht).le

theorem centres_bill (S : Finset Point) (q : ℕ → Point) :
    S.card ≤ (centres S q).card + 3 * bill S q :=
  (common_count S q).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (missing_le_bill S q)) _)

#print axioms Step.out
#print axioms Step.flip
#print axioms Step.rev
#print axioms arrow_out
#print axioms common_count
#print axioms common_of_all
#print axioms missing_le_bill
#print axioms centres_bill

/-- A legal seed (x,y,a) has its specific initial value a, a true first
triple, and nine genuine transitions J_y J_x. -/
structure Walk (S : Finset Point) (s : Triple) (q : ℕ → Point) : Prop where
  start : q 0 = s.2.2
  arrow : Arrow S q s.1 s.2.1
  distinct : Set.InjOn q ↑(range 10)
  first : ∃ t, Regular S (q 0) (q 1) t

def tuples (S : Finset Point) := S ×ˢ (S ×ˢ S)

def seeds (S : Finset Point) :=
  (tuples S).filter fun s => ∃ q, Walk S s q

def chain (S : Finset Point) (s : Triple) : ℕ → Point :=
  if h : ∃ q, Walk S s q then Classical.choose h else fun _ => s.2.2

variable {s t : Triple} {i : ℕ}

theorem hasWalk (hs : s ∈ seeds S) : Walk S s (chain S s) := by
  have h := (mem_filter.mp hs).2
  rw [chain,dite_eq_left h]
  exact Classical.choose_spec h

theorem Walk.mem (h : Walk S s q) (hi : i < 10) : q i ∈ S := by
  cases i with
  | zero =>
    obtain ⟨_,a,_⟩ := h.arrow 0 (by decide)
    exact a.q_mem
  | succ j =>
    obtain ⟨_,_,b⟩ := h.arrow j hi
    exact b.q_mem

theorem Walk.noncollinear (h : Walk S s q) :
    ¬ ∃ l, IsLine l ∧ ∀ j, j < 10 → q j ∈ l := by
  rintro ⟨l,hl,hm⟩
  obtain ⟨_,g⟩ := h.first
  have hc := (g.through hl (hm 0 (by decide)) (hm 1 (by decide))).1
  have sub : (range 10).image q ⊆ pointsOn S l := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mem_pointsOn.mpr ⟨h.mem (mem_range.mp hj), hm j (mem_range.mp hj)⟩
  have := card_le_card sub
  rw [card_image_of_injOn h.distinct,card_range,hc] at this
  omega

theorem Walk.unique (h : Walk S s q) {r : ℕ → Point} (k : Walk S s r)
    (hi : i < 10) : q i = r i := by
  induction i with
  | zero => exact h.start.trans k.start.symm
  | succ i ih =>
    have f := Step.flip (show Step S (q i) (q (i+1)) s.1 s.2.1 from h.arrow i hi)
    rw [ih (by omega)] at f
    exact f.out (Step.flip (show Step S (r i) (r (i+1)) s.1 s.2.1 from k.arrow i hi))

/-- At a fixed index the anchor pair and x recover y, then the entire prefix. -/
theorem recover_seed {r : ℕ → Point} (h : Walk S s q) (k : Walk S t r)
    (hi : i < 8) (he : anchors q i = anchors r i) (hx : s.1 = t.1) : s = t := by
  have h₀ := congrArg Prod.fst he
  have h₁ := congrArg (fun z : Triple => z.2.1) he
  change q i = r i at h₀
  change q (i+1) = r (i+1) at h₁
  have f : Step S (q i) (q (i+1)) s.1 s.2.1 := h.arrow i (by omega)
  rw [h₀,h₁,hx] at f
  have hy := f.out (z := t.2.1) (k.arrow i (by omega))
  have back : ∀ j, j < 10 → q j = r j → q 0 = r 0 := by
    intro j
    induction j with
    | zero => exact fun _ e => e
    | succ j ih =>
      intro hj e
      have f := Step.rev (Step.flip
        (show Step S (q j) (q (j+1)) s.1 s.2.1 from h.arrow j hj))
      rw [hx,hy,e] at f
      exact ih (by omega) (f.out (Step.rev (Step.flip
        (show Step S (r j) (r (j+1)) t.1 t.2.1 from k.arrow j hj))))
  exact Prod.ext hx (Prod.ext hy (h.start.symm.trans ((back i (by omega) h₀).trans k.start)))

def atIndex (S : Finset Point) (i : ℕ) (s : Triple) := anchors (chain S s) i

theorem fiber_bound (S : Finset Point) (hi : i < 8) (t : Triple) :
    ((seeds S).filter fun s => atIndex S i s = t).card ≤ (bucket S t).card := by
  let A := (seeds S).filter fun s => atIndex S i s = t
  have inj : Set.InjOn Prod.fst (A : Set Triple) := by
    intro u hu v hv e
    obtain ⟨hu,h₁⟩ := mem_filter.mp hu
    obtain ⟨hv,h₂⟩ := mem_filter.mp hv
    exact recover_seed (hasWalk hu) (hasWalk hv) hi (h₁.trans h₂.symm) e
  have sub : A.image Prod.fst ⊆ bucket S t := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hseed,rfl⟩ := mem_filter.mp hu
    have h := hasWalk hseed
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hseed).1).1,u.2.1,
      h.arrow i (by omega),h.arrow (i+1) (by omega)⟩
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

def energy (S : Finset Point) := ∑ t ∈ tuples S, (bucket S t).card * loss S t

theorem index_bill (S : Finset Point) (hi : i < 8) :
    ∑ s ∈ seeds S, loss S (atIndex S i s) ≤ energy S := by
  have maps : ∀ s ∈ seeds S, atIndex S i s ∈ tuples S := by
    intro s hs
    have h := hasWalk hs
    exact mem_product.mpr ⟨h.mem (i := i) (by omega),
      mem_product.mpr ⟨h.mem (i := i+1) (by omega),h.mem (i := i+2) (by omega)⟩⟩
  rw [← sum_fiberwise_of_maps_to' maps]
  apply sum_le_sum
  intro t _
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (fiber_bound S hi t)

theorem total_bill (S : Finset Point) :
    ∑ s ∈ seeds S, bill S (chain S s) ≤ 8 * energy S := by
  unfold bill
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range 8, energy S := by
      apply sum_le_sum
      intro i hi
      exact index_bill S (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem window {k : ℕ} (h : 24 * energy S < (S.card - k) * (seeds S).card) :
    ∃ q : ℕ → Point, Set.InjOn q ↑(range 10) ∧
      (∀ i, i < 10 → q i ∈ S) ∧ (¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l) ∧
      k < (centres S q).card := by
  by_contra bad
  have bound : ∑ _s ∈ seeds S, (S.card - k) ≤ ∑ s ∈ seeds S, 3 * bill S (chain S s) := by
    apply sum_le_sum
    intro s hs
    have g := hasWalk hs
    have hsmall : (centres S (chain S s)).card ≤ k := by
      by_contra! large
      exact bad ⟨_,g.distinct,fun _ hi => g.mem hi,g.noncollinear,large⟩
    have := centres_bill S (chain S s)
    omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm (seeds S).card,← mul_sum] at bound
  have := total_bill S
  omega

#print axioms hasWalk
#print axioms Walk.mem
#print axioms Walk.unique
#print axioms Walk.noncollinear
#print axioms recover_seed
#print axioms fiber_bound
#print axioms index_bill
#print axioms total_bill
#print axioms window

/-! Split the energy into missing predictions and disagreements. -/

def rowMass (S : Finset Point) (a b : Point) :=
  ∑ c ∈ S, (bucket S (a,b,c)).card

theorem row_union (S : Finset Point) (a b : Point) :
    (S.biUnion fun c => bucket S (a,b,c)).card = rowMass S a b := by
  apply card_biUnion
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨y,f,h⟩ := (mem_filter.mp hi).2
  obtain ⟨z,g,k⟩ := (mem_filter.mp hj).2
  have he : y = z := Step.out f g
  subst z
  exact ne (Step.out (Step.flip h) (Step.flip k))

theorem row_le (S : Finset Point) (a b : Point) : rowMass S a b ≤ S.card := by
  rw [← row_union]
  apply card_le_card
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

def splitEnergy (S : Finset Point) := ∑ a ∈ S, ∑ b ∈ S,
  ((rowMass S a b)^2 - ∑ c ∈ S, (bucket S (a,b,c)).card^2)

def holeEnergy (S : Finset Point) := ∑ a ∈ S, ∑ b ∈ S,
  rowMass S a b * (S.card - rowMass S a b)

theorem row_decomposition (S : Finset Point) (a b : Point) :
    ∑ c ∈ S, (bucket S (a,b,c)).card * loss S (a,b,c) =
      rowMass S a b * (S.card - rowMass S a b) +
      ((rowMass S a b)^2 - ∑ c ∈ S, (bucket S (a,b,c)).card^2) := by
  let d := rowMass S a b
  let m (c) := (bucket S (a,b,c)).card
  have hd : d ≤ S.card := row_le S a b
  have hsum : ∑ c ∈ S, m c = d := rfl
  have hsq : ∑ c ∈ S, m c ^ 2 ≤ d^2 := by
    calc
      _ ≤ ∑ c ∈ S, m c * d := by
        apply sum_le_sum
        intro c hc
        rw [sq]
        exact Nat.mul_le_mul_left _ (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hc)
      _ = _ := by rw [← sum_mul,hsum,sq]
  have e : ∑ c ∈ S, m c * (S.card - m c) + ∑ c ∈ S, m c^2 = d * S.card := by
    rw [← sum_add_distrib,← hsum,sum_mul]
    apply sum_congr rfl
    intro c _
    have hmc : m c ≤ S.card := card_le_card (filter_subset _ _)
    rw [sq,← Nat.mul_add,Nat.sub_add_cancel hmc]
  have f : d * (S.card - d) + d^2 = d * S.card := by
    rw [sq,← Nat.mul_add,Nat.sub_add_cancel hd]
  change ∑ c ∈ S, m c * (S.card - m c) = d * (S.card - d) + (d^2 - ∑ c ∈ S, m c^2)
  omega

theorem energy_decomposition (S : Finset Point) :
    energy S = holeEnergy S + splitEnergy S := by
  unfold energy tuples holeEnergy splitEnergy
  rw [sum_product,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [sum_product,← sum_add_distrib]
  exact sum_congr rfl fun b _ => row_decomposition S a b

#print axioms row_union
#print axioms row_le
#print axioms row_decomposition
#print axioms energy_decomposition

end Orchard.RealRows.Phase81
