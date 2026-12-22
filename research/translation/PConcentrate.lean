import research.translation.PLive
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

/-! A sparse exceptional pair relation and disjoint colours suffice.
The number of colours never enters the concentration argument. -/

variable {T : Triples} {E : Point → Point → Prop}

def edge (E : Point → Point → Prop) (x y : Point) := E x y ∨ E y x
def keep (T : Triples) (E : Point → Point → Prop) (x y z : Point) :=
  T x y z ∧ ¬ edge E x y ∧ ¬ edge E x z ∧ ¬ edge E y z

theorem keep_linear (h : linearTriple S T) : linearTriple S (keep T E) := by
  rintro x y z ⟨e,a,b,c⟩
  obtain ⟨r,v,w⟩ := h e
  exact ⟨r,⟨v,fun k => a k.symm,c,b⟩,w,b,a,fun k => c k.symm⟩

def misses (S : Finset Point) (T : Triples) (x y : Point) :=
  x ≠ y ∧ ¬ ∃ z ∈ S, T x y z

theorem miss_mass (S T) : Grid.mass S S (misses S T) = uncovered S T := by
  rw [Grid.rowCount,uncovered]
  apply sum_congr rfl
  intro x _
  congr 1
  ext y
  simp only [mem_filter,misses]

theorem mono (S : Finset Point) {E F : Point → Point → Prop}
    (h : ∀ x ∈ S, ∀ y ∈ S, E x y → F x y) : Grid.mass S S E ≤ Grid.mass S S F := by
  rw [Grid.rowCount,Grid.rowCount]
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,h x hx y hy e⟩

theorem keep_loss (h : linearTriple S T) (E : Point → Point → Prop) :
    uncovered S (keep T E) ≤ uncovered S T + 6 * Grid.mass S S E := by
  let via := fun x y => ∃ z, Regular S x y z ∧ edge E x z
  have v : Grid.mass S S via ≤ Grid.mass S S (edge E) := by
    rw [Grid.rowCount,Grid.rowCount]
    apply sum_le_sum
    intro x _
    apply mate_bound (S := S) x
    intro y hy
    obtain ⟨_,z,r,hz⟩ := mem_filter.mp hy
    exact ⟨z,mem_filter.mpr ⟨r.r_mem,hz⟩,r⟩
  have e : Grid.mass S S (edge E) ≤ 2 * Grid.mass S S E := by
    rw [two_mul]
    conv => rhs; rhs; rw [Grid.transpose]
    exact mass_or _ _ _
  rw [← miss_mass,← miss_mass]
  have u := mass_or S via (fun x y => via y x)
  rw [← Grid.transpose S S via] at u
  let X := fun x y => edge E x y ∨ via x y ∨ via y x
  have k : Grid.mass S S X ≤ Grid.mass S S (edge E) +
      Grid.mass S S (fun x y => via x y ∨ via y x) := mass_or _ _ _
  apply le_trans _ ((mass_or S (misses S T) X).trans (Nat.add_le_add_left
    (show Grid.mass S S X ≤ 6 * Grid.mass S S E by omega) _))
  apply mono
  rintro x _ y _ ⟨n,z⟩
  by_cases a : ∃ u ∈ S, T x y u
  · obtain ⟨u,hu,tu⟩ := a
    right
    by_contra bad
    exact z ⟨u,hu,tu,fun e => bad (.inl e),
      fun e => bad (.inr (.inl ⟨u,(h tu).1,e⟩)),
      fun e => bad (.inr (.inr ⟨u,(h tu).1.swap,e⟩))⟩
  exact .inl ⟨n,a⟩

/-- Select the colour of a minimum-deficit vertex. Every point outside
that colour is unpaid in that row. -/
theorem concentrate {ι : Type} (I : Finset ι) (F : ι → Finset Point) (h : linearTriple S T)
    (hn : 3 ≤ S.card) (hu : 4 * uncovered S T ≤ S.card^2)
    (sep : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ F i, x ∈ F j → i = j)
    (col : ∀ x y z, T x y z → ∃ i ∈ I, x ∈ F i ∧ y ∈ F i ∧ z ∈ F i) :
    ∃ i ∈ I, ∃ U : Triples, linearTriple S U ∧
      (∀ x y z, U x y z → T x y z ∧ x ∈ F i) ∧ uncovered S U ≤ 2 * uncovered S T := by
  let m := fun x => (S.filter (misses S T x)).card
  obtain ⟨p,hp,k⟩ := exists_min_image S m (card_pos.mp (by omega))
  have b : S.card*m p ≤ uncovered S T := by
    rw [← miss_mass,Grid.rowCount]
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s := S) (fun x hx => k x hx))
  obtain ⟨i,hi,pi⟩ : ∃ i ∈ I, p ∈ F i := by
    by_contra! e
    have sub : S.erase p ⊆ S.filter (misses S T p) := by
      intro y hy
      obtain ⟨n,s⟩ := mem_erase.mp hy
      refine mem_filter.mpr ⟨s,n.symm,?_⟩
      rintro ⟨z,_,t⟩
      obtain ⟨i,hi,a,_⟩ := col _ _ _ t
      exact e i hi a
    have w := card_le_card sub
    rw [card_erase_of_mem hp] at w
    have l := Nat.mul_le_mul_left S.card (show S.card-1 ≤ m p from w)
    rw [Nat.mul_sub_one] at l
    nlinarith [Nat.sub_le_iff_le_add.mp (l.trans b)]
  let U := fun x y z => T x y z ∧ x ∈ F i
  refine ⟨i,hi,U,?_,fun _ _ _ t => t,?_⟩
  · rintro x y z ⟨t,a⟩
    obtain ⟨j,hj,xj,yj,_⟩ := col _ _ _ t
    obtain rfl := sep i hi j hj x a xj
    exact ⟨(h t).1,⟨(h t).2.1,yj⟩,(h t).2.2,a⟩
  have u : Grid.mass S S (fun x _ => misses S T p x) ≤ uncovered S T := by
    rw [Grid.transpose,Grid.rowCount,sum_const,smul_eq_mul]
    exact b
  rw [← miss_mass,two_mul]
  apply le_trans _ ((mass_or S (misses S T) (fun x _ => misses S T p x)).trans
    (Nat.add_le_add (miss_mass S T).le u))
  apply mono
  rintro x hx y _ ⟨n,e⟩
  by_cases a : x ∈ F i
  · exact .inl ⟨n,fun ⟨z,hz,t⟩ => e ⟨z,hz,t,a⟩⟩
  right
  refine ⟨fun eq => a (eq ▸ pi),?_⟩
  rintro ⟨z,_,t⟩
  obtain ⟨j,hj,pj,xj,_⟩ := col _ _ _ t
  exact a (sep i hi j hj p pi pj ▸ xj)

end Orchard.RealRows.TheoremC.Pencil
