import research.translation.PCrossing

/-! A rectangular neighbourhood bound with a cubic numerator. Repeated vertices
are allowed in the double count. The extracted object is a set of distinct edges. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.Grid

variable {X Y : Type*} (A : Finset X) (B : Finset Y) (E : X → Y → Prop)

private def common (x z : X) : ℕ :=
  ∑ y ∈ B, if E x y then (if E z y then 1 else 0) else 0

private theorem common_sum :
    (∑ p ∈ A ×ˢ A, common B E p.1 p.2) =
      ∑ y ∈ B, (∑ x ∈ A, if E x y then (1:ℕ) else 0)^2 := by
  unfold common
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_product,sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x y <;> simp [hx]

private theorem common_square :
    (∑ p ∈ A ×ˢ A, common B E p.1 p.2 ^ 2) =
      ∑ p ∈ (A ×ˢ B).filter (fun p => E p.1 p.2),
        mass (A.filter (fun z => E z p.2)) (B.filter (E p.1)) E := by
  rw [sum_filter,sum_product,sum_product]
  refine sum_congr rfl fun x _ => ?_
  have h (z : X) : common B E x z ^ 2 =
      ∑ y ∈ B, if E x y then (if E z y then common B E x z else 0) else 0 := by
    rw [sq]
    conv => lhs; lhs; unfold common
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases hx : E x y <;> by_cases hz : E z y <;> simp [hx,hz]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : E x y
  · simp only [hx,ite_true,mass,sum_filter,common]
  · simp [hx]

/-- There is an actual anchor edge, even when the graph has no simple four-cycle. -/
theorem extract_cubic (hz : 0 < mass A B E) :
    ∃ a ∈ A, ∃ b ∈ B, E a b ∧
      mass A B E ^ 3 ≤ A.card^2 * B.card^2 *
        mass (A.filter (fun x => E x b)) (B.filter (E a)) E := by
  let edges := (A ×ˢ B).filter (fun p => E p.1 p.2)
  let f := fun p : X × Y => mass (A.filter (fun x => E x p.2)) (B.filter (E p.1)) E
  have he : edges.card = mass A B E := by
    simp only [edges,card_filter,sum_product,mass]
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := exists_max_image edges f (card_pos.mp (he.symm ▸ hz))
  obtain ⟨h,e⟩ := mem_filter.mp hab
  refine ⟨a,(mem_product.mp h).1,b,(mem_product.mp h).2,e,?_⟩
  have h₁ := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ))
    (fun y => ∑ x ∈ A, if E x y then (1:ℕ) else 0)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← common_sum] at h₁
  have h₂ := sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1:ℕ))
    (fun p => common B E p.1 p.2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_product,common_square] at h₂
  have h₃ : (∑ p ∈ edges, f p) ≤ mass A B E * f (a,b) := by
    rw [← he]
    exact sum_le_card_nsmul edges f _ hmax
  have h₀ : mass A B E ^ 2 ≤ B.card * ∑ p ∈ A ×ˢ A, common B E p.1 p.2 := by
    rw [transpose]
    exact h₁
  apply Nat.le_of_mul_le_mul_left _ hz
  calc
    _ = (mass A B E ^ 2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h₀ 2
    _ = B.card^2 * (∑ p ∈ A ×ˢ A, common B E p.1 p.2)^2 := mul_pow _ _ _
    _ ≤ B.card^2 * (A.card * A.card * (mass A B E * f (a,b))) :=
      Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_left _ h₃))
    _ = _ := by unfold f; ring

private def belongs (F : X → Finset Y) (i : X) (y : Y) : Prop := y ∈ F i

/-- Positive excess is charged on ordered pairs of distinct indices.
Natural subtraction implements the positive part. -/
def excess (F : X → Finset Y) (K : ℕ) (i j : X) : ℕ :=
  if j = i then 0 else K * B.card * (F i ∩ F j).card - (F i).card * (F j).card

def totalExcess (F : X → Finset Y) (K : ℕ) :=
  ∑ i ∈ A, ∑ j ∈ A, excess B F K i j

theorem no_excess (F : X → Finset Y) (K : ℕ)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      K * B.card * (F i ∩ F j).card ≤ (F i).card * (F j).card) :
    totalExcess A B F K = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  by_cases e : j = i
  · simp [excess,e]
  simp [excess,e,Nat.sub_eq_zero_of_le (sep i hi j hj (Ne.symm e))]

theorem second_moment_excess (F : X → Finset Y) (K : ℕ)
    (sub : ∀ i ∈ A, F i ⊆ B) :
    K * (∑ i ∈ A, (F i).card)^2 + (∑ i ∈ A, (F i).card^2) ≤
      K * B.card * (∑ i ∈ A, (F i).card) + (∑ i ∈ A, (F i).card) * (∑ i ∈ A, (F i).card) +
      totalExcess A B F K := by
  let R := belongs F
  let m := fun i => (F i).card
  let Q := ∑ i ∈ A, m i
  have e : Q = mass A B R := by
    rw [rowCount]
    refine sum_congr rfl fun i hi => congrArg card ?_
    ext y
    rw [mem_filter]
    exact (and_iff_right_of_imp (show y ∈ F i → y ∈ B from fun h => sub i hi h)).symm
  have h := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ))
    (fun y => ∑ i ∈ A, if R i y then (1:ℕ) else 0)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← common_sum] at h
  have lower : Q^2 ≤ B.card * ∑ p ∈ A ×ˢ A, common B R p.1 p.2 := by
    rw [e,transpose]
    exact h
  have row (i : X) (hi : i ∈ A) :
      K * B.card * (∑ j ∈ A, common B R i j) + m i ^ 2 ≤ K * B.card * m i + m i * Q +
        (∑ j ∈ A, excess B F K i j) := by
    have cell (j : X) (hj : j ∈ A) : K * B.card * common B R i j +
        (if j = i then m i ^ 2 else 0) ≤
        (if j = i then K * B.card * m i else 0) + m i * m j + excess B F K i j := by
      have eq : common B R i j = (F i ∩ F j).card := by
        have eq' : B.filter (R i) = F i := by
          ext y
          simp only [mem_filter,R,belongs,and_iff_right_of_imp (show y ∈ F i → y ∈ B from
            fun h => sub i hi h)]
        rw [common,← sum_filter,eq',sum_boole]
        exact congrArg card (by ext y; simp [R,belongs])
      rw [eq]
      by_cases hij : j = i
      · subst j
        simp [m,sq,excess]
      · simp only [excess,ite_eq_right hij,zero_add,add_zero,m]
        omega
    simpa only [← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hi,Q] using sum_le_sum cell
  have upper : K * B.card * (∑ p ∈ A ×ˢ A, common B R p.1 p.2) + (∑ i ∈ A, m i ^ 2) ≤
      K * B.card * Q + Q * Q + totalExcess A B F K := by
    rw [sum_product,mul_sum,← sum_add_distrib]
    refine (sum_le_sum row).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,totalExcess]
  have hK := Nat.mul_le_mul_left K lower
  rw [← mul_assoc] at hK
  exact (Nat.add_le_add_right hK _).trans upper

theorem second_moment (F : X → Finset Y) (K : ℕ)
    (sub : ∀ i ∈ A, F i ⊆ B)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      K * B.card * (F i ∩ F j).card ≤ (F i).card * (F j).card) :
    K * (∑ i ∈ A, (F i).card)^2 + (∑ i ∈ A, (F i).card^2) ≤
      K * B.card * (∑ i ∈ A, (F i).card) + (∑ i ∈ A, (F i).card) * (∑ i ∈ A, (F i).card) := by
  simpa only [no_excess A B F K sep,add_zero] using second_moment_excess A B F K sub

/-- Total membership of a family whose distinct members have small intersections.
The scale K clears denominators in the pairwise hypothesis. -/
theorem membership_bound (F : X → Finset Y) (K : ℕ)
    (sub : ∀ i ∈ A, F i ⊆ B)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      K * B.card * (F i ∩ F j).card ≤ (F i).card * (F j).card) :
    (K-1) * (∑ i ∈ A, (F i).card) ≤ K * B.card := by
  let Q := ∑ i ∈ A, (F i).card
  change (K-1)*Q ≤ K * B.card
  by_cases z : Q = 0
  · simp [z]
  by_cases k : K = 0
  · simp [k]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  have v : K * Q^2 ≤ K * B.card * Q + Q * Q :=
    (Nat.le_add_right _ _).trans (second_moment A B F K sub sep)
  rw [show K = (K-1)+1 by omega] at v
  rw [add_mul,one_mul,sq,← mul_assoc (K-1) Q Q] at v
  exact Nat.le_of_add_le_add_right (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero k)] at v; exact v)

/-- A large member follows from near coverage by ordered pairs, without
requiring that pairs be assigned to members uniquely. -/
theorem large_member (F : X → Finset Y) (K : ℕ) (ha : A.Nonempty)
    (sub : ∀ i ∈ A, F i ⊆ B)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      K * B.card * (F i ∩ F j).card ≤ (F i).card * (F j).card) :
    ∃ i ∈ A, (K-1) * (A.biUnion fun j => F j ×ˢ F j).card ≤ K * B.card * (F i).card := by
  obtain ⟨i,hi,top⟩ := exists_max_image A (fun j => (F j).card) ha
  refine ⟨i,hi,?_⟩
  have hu : (A.biUnion fun j => F j ×ˢ F j).card ≤
      (∑ j ∈ A, (F j).card) * (F i).card := by
    rw [sum_mul]
    apply card_biUnion_le.trans
    refine sum_le_sum fun j hj => ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ (top j hj)
  exact (Nat.mul_le_mul_left _ hu).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (membership_bound A B F K sub sep))

/-- Keeping the diagonal correction makes a fixed overlap fraction sufficient. -/
theorem strong_member_excess (F : X → Finset Y) (ha : A.Nonempty)
    (sub : ∀ i ∈ A, F i ⊆ B)
    {d : ℕ} (cover : B.card^2 ≤ (∑ i ∈ A, (F i).card^2) + d) :
    ∃ i ∈ A, B.card * (B.card - (F i).card) ≤ 2*d + totalExcess A B F 3 := by
  obtain ⟨i,hi,top⟩ := exists_max_image A (fun j => (F j).card) ha
  refine ⟨i,hi,?_⟩
  let M := ∑ j ∈ A, (F j).card
  have u : (∑ j ∈ A, (F j).card^2) ≤ M * (F i).card := by
    unfold M
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (top j hj)
  have h := second_moment_excess A B F 3 sub
  have t : B.card * M ≤ B.card^2 + (d + totalExcess A B F 3) := by
    change 3 * M^2 + _ ≤ 3 * B.card * M + M*M + totalExcess A B F 3 at h
    nlinarith only [h,cover,sq_nonneg ((M:ℤ)-B.card)]
  have l := card_le_card (sub i hi)
  by_cases z : B.card = 0
  · simp [z]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.sub_le_iff_le_add]
  nlinarith only [Nat.mul_le_mul_right (F i).card t, Nat.mul_le_mul_right (d + totalExcess A B F 3) l,
    Nat.mul_le_mul_left B.card (cover.trans (Nat.add_le_add_right u d))]

theorem strong_member (F : X → Finset Y) (ha : A.Nonempty)
    (sub : ∀ i ∈ A, F i ⊆ B)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      3 * B.card * (F i ∩ F j).card ≤ (F i).card * (F j).card)
    {d : ℕ} (cover : B.card^2 ≤ (∑ i ∈ A, (F i).card^2) + d) :
    ∃ i ∈ A, B.card * (B.card - (F i).card) ≤ 2*d := by
  simpa only [no_excess A B F 3 sep,add_zero] using strong_member_excess A B F ha sub cover

#print axioms second_moment_excess
#print axioms strong_member_excess
#print axioms second_moment
#print axioms strong_member
#print axioms large_member
#print axioms membership_bound

#print axioms extract_cubic
end Orchard.Grid

namespace Orchard.RealRows.TheoremC.APcover
open Homogeneous (det lift)
variable {U : Finset Point} {K : ℕ} {A B : Finset ℕ} {h v : Rechart}

/-- Extract only points of the original overlap. Any pointwise degree
bound on U in the ambient configuration remains applicable. -/
theorem rectangular_lattice (r : APcover h K A U) (c : APcover v K B U)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0) (hz : 0 < U.card) :
    ∃ M : ℕ, Lattice U K M ∧ U.card^3 ≤ A.card^2 * B.card^2 * M := by
  obtain ⟨E,e,⟨g⟩⟩ := r.assign c (Finset.Subset.refl U) away
  rw [← e] at hz ⊢
  obtain ⟨w⟩ := g.common hz
  obtain ⟨i,hi,j,hj,_,bound⟩ := Grid.extract_cubic A B E hz
  exact ⟨_,w.lattice i hi j hj,bound⟩

#print axioms rectangular_lattice
end Orchard.RealRows.TheoremC.APcover
