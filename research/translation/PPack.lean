import research.translation.PLive
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {t : ℕ} {g : Rechart}
def close (S : Finset Point) (t : ℕ) (g : Rechart) (x y : Point) :=
  g.good x ∧ g.good y ∧ (g.image y).1 = (g.image x).1 ∧
  Rechart.step S g y = Rechart.step S g x ∧
  ∃ i : ℕ, i ≤ 2*t ∧ g.Y y = g.Y x + (i-(t:ℝ))*Rechart.step S g x

theorem offset {d : Run} {s : ℝ} (h : ∀ i, i+1 < d.m →
    g.Y (d.q (i+1)) = g.Y (d.q i) + s) (i) (hi : i < d.m) :
    g.Y (d.q i) = g.Y (d.q 0) + i*s := by
  induction i with
  | zero => simp
  | succ i ih => rw [h i hi,ih (by omega),Nat.cast_succ]; ring

/-- Every interior witness used by the packing is itself active in the same chart. -/
theorem active_neighbours (hx : x ∈ active S t g) :
    t ≤ ((active S t g).filter (close S t g x)).card := by
  obtain ⟨_,p,z,d,i,b,c,u,flip,hi,hj,rfl,_e,ht⟩ := mem_filter.mp hx
  obtain ⟨s,ns,_,inc⟩ := u.increment
  let j := fun a => (min i (d.m-1-t)) + a
  have bounds (a) (ha : a ∈ range t) :
      0 < j a ∧ j a + 1 < d.m ∧ i ≤ j a + t ∧ j a ≤ i+t := by
    have := mem_range.mp ha
    unfold j
    omega
  have canon (k) (hk : 0 < k) (he : k+1 < d.m) :
      Rechart.step S g (d.q k) = |s| := by rw [u.canonical k hk he,inc k he,add_sub_cancel_left]
  conv_lhs => rw [← card_range t]
  apply card_le_card_of_injOn (fun a => d.q (j a))
  · intro a ha
    obtain ⟨f,e,l,r⟩ := bounds a ha
    have k := u.first (j a) (by omega)
    have v := u.first i (by omega)
    have act : Live S t g p (d.q (j a)) (d.r (j a)) :=
      ⟨d,j a,b,c,u,flip,f,e,rfl,rfl,ht⟩
    refine mem_filter.mpr ⟨act.mem,v.1,k.1,k.2.trans v.2.symm,
      (canon _ f e).trans (canon i hi hj).symm,?_⟩
    rw [canon i hi hj,offset inc i (by omega),offset inc (j a) (by omega)]
    rcases le_total 0 s with pos|neg
    · refine ⟨j a+t-i,by omega,?_⟩
      rw [abs_of_nonneg pos,Nat.cast_sub l,Nat.cast_add (j a) t]; ring
    refine ⟨i+t-j a,by omega,?_⟩
    rw [abs_of_nonpos neg,Nat.cast_sub r,Nat.cast_add i t]; ring
  intro a ha b hb eq
  have := bounds a ha
  have := bounds b hb
  have he : j a = j b := by_contra fun n => u.valid.q_ne (by omega) (by omega) n eq
  exact Nat.add_left_cancel he

theorem neighbours (hx : x ∈ active S t g) :
    t ≤ (S.filter (close S t g x)).card := by
  exact (active_neighbours hx).trans (card_le_card (filter_subset_filter _
    (show active S t g ⊆ S from filter_subset _ _)))

theorem pack (ht : 0 < t) (U S : Finset Point) (f : Point → Finset Point)
    (h : ∀ p ∈ U, f p ⊆ S) (k : ∀ p ∈ U, t ≤ (f p).card) :
    ∃ A ⊆ U, A.card*t ≤ S.card ∧ ∀ p ∈ U, ∃ q ∈ A, ∃ r ∈ f p, r ∈ f q := by
  classical
  · let D := fun A : Finset Point => ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ f x, z ∈ f y → x = y
    obtain ⟨A,ha,max⟩ := exists_max_image (U.powerset.filter D) card
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [D]⟩⟩
    obtain ⟨sub,d⟩ := mem_filter.mp ha
    have a := mem_powerset.mp sub
    refine ⟨A,a,?_,?_⟩
    · have i : A.biUnion f ⊆ S := by
        intro p hp
        obtain ⟨q,hq,e⟩ := mem_biUnion.mp hp
        exact h _ (a hq) e
      apply le_trans _ (card_le_card i)
      rw [card_biUnion]
      · simpa only [sum_const,smul_eq_mul] using
          (sum_le_sum (s := A) (fun x hx => k x (a hx)))
      intro x hx y hy ne
      exact disjoint_left.mpr fun z hz h' => ne (d x hx y hy z hz h')
    intro p hp
    by_contra! n
    have np : p ∉ A := by
      intro u
      obtain ⟨z,hz⟩ := card_pos.mp (ht.trans_le (k p hp))
      exact n p u z hz hz
    have di : D (insert p A) := by
      intro x hx y hy z hz h'
      rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hy with rfl|hy1
      · rfl
      · exact (n _ hy1 _ hz h').elim
      · exact (n _ hx1 _ h' hz).elim
      exact d x hx1 y hy1 z hz h'
    have := max _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp a),di⟩)
    rw [card_insert_of_notMem np] at this
    omega

end Orchard.RealRows.TheoremC.Pencil
