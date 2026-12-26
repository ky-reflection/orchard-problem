import Orchard.ClosedCoset
import Mathlib.Tactic.Linarith

open Finset
namespace OrchardAudit86
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def miss (U : Finset G) (f : G → G) := U.filter (fun x => f x ∉ U)

omit [AddCommGroup G] in theorem miss_comp (U : Finset G) (f g : G → G) (hi : Function.Injective g) :
    (miss U (fun x => f (g x))).card ≤ (miss U f).card + (miss U g).card := by
  let T := U.filter (fun x => g x ∈ U ∧ f (g x) ∉ U)
  have h : miss U (fun x => f (g x)) ⊆ T ∪ miss U g := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases h : g x ∈ U
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨a,h,b⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨a,h⟩))
  have ht : T.card ≤ (miss U f).card := by
    apply card_le_card_of_injOn g _ hi.injOn
    intro x hx
    exact mem_filter.mpr (mem_filter.mp hx).2
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right ht _))

def differences (U : Finset G) : Finset G := (U ×ˢ U).image fun p => p.1 - p.2

theorem diff_iff (U : Finset G) (h : G) :
    h ∈ differences U ↔ ∃ x ∈ U, ∃ y ∈ U, x-y=h := by
  simp [differences,Finset.mem_image]
  grind

omit [AddCommGroup G] in theorem has_hit (U : Finset G) (f : G → G) (h : (miss U f).card < U.card) :
    ∃ t ∈ U, f t ∈ U := by
  by_contra! hc
  have e : U ⊆ miss U f := fun x hx => mem_filter.mpr ⟨hx,hc x hx⟩
  exact (Nat.not_le.mpr h) (card_le_card e)

theorem diff_miss (U : Finset G) (κ : G) (d : ℕ)
    (ok : ∀ x ∈ U, (miss U (fun t => κ-(x+t))).card ≤ d)
    (h : G) (hh : h ∈ differences U) :
    (miss U (fun t => t+h)).card ≤ 2*d := by
  obtain ⟨x,hx,y,hy,rfl⟩ := (diff_iff U h).mp hh
  have e : (fun t => t+(x-y)) = (fun t => κ-(y+(κ-(x+t)))) := by ext;abel
  rw [e,two_mul]
  exact (miss_comp U (fun t => κ-(y+t)) (fun t => κ-(x+t))
    (fun _ _ he => add_left_cancel (sub_right_injective he))).trans
    (Nat.add_le_add (ok y hy) (ok x hx))

theorem diff_size (U : Finset G) (κ : G) (d : ℕ)
    (ok : ∀ x ∈ U, (miss U (fun t => κ-(x+t))).card ≤ d) :
    (differences U).card * (U.card-2*d) ≤ U.card^2 := by
  let X := U ×ˢ U
  let p : G × G → G := fun z => z.1-z.2
  have h : ∀ z ∈ X, p z ∈ differences U := fun z hz => mem_image_of_mem p hz
  have hf := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  have lo (i : G) (hi : i ∈ differences U) :
      U.card-2*d ≤ (X.filter (fun z => p z = i)).card := by
    have m := diff_miss U κ d ok i hi
    let V := U.filter (fun t => t+i ∈ U)
    have he : V.card + (miss U (fun t => t+i)).card = U.card :=
      card_filter_add_card_filter_not (fun t => t+i ∈ U)
    have he' : U.card-2*d ≤ V.card := by omega
    apply he'.trans
    apply card_le_card_of_injOn (fun t => (t+i,t))
    · intro t ht
      obtain ⟨ht,ht'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht', ht⟩,by simp [p]⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  simp only [sum_const, smul_eq_mul, mul_one] at hf
  have v := sum_le_sum lo
  rw [hf, sum_const,smul_eq_mul] at v
  simpa [X,sq] using v

/-- Finite recovery from uniform near-closure on the good subset U itself. -/
theorem near_closure (U : Finset G) (κ : G) (d : ℕ)
    (large : 4*d < U.card)
    (ok : ∀ x ∈ U, (miss U (fun t => κ-(x+t))).card ≤ d) :
    ∃ B : Finset G, U ⊆ B ∧ Orchard.CompletionClosed κ B ∧
      B.card * (U.card-2*d) ≤ U.card^2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  let H := differences U
  have hd (x y : G) (hx : x ∈ U) (hy : y ∈ U) : x-y ∈ H :=
    (diff_iff U _).mpr ⟨x,hx,y,hy,rfl⟩
  have neg (h : G) (hh : h ∈ H) : -h ∈ H := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (diff_iff U h).mp hh
    rw [neg_sub]
    exact hd y x hy hx
  have add (h k : G) (hh : h ∈ H) (hk : k ∈ H) : h+k ∈ H := by
    have st := miss_comp U (fun t => t+k) (fun t => t+h) (fun _ _ he => add_right_cancel he)
    have hm := diff_miss U κ d ok h hh
    have km := diff_miss U κ d ok k hk
    obtain ⟨t,ht,hit⟩ := has_hit U (fun t => t+h+k) (by omega)
    have e : h+k=(t+h+k)-t := by abel
    rw [e]
    exact hd _ _ hit ht
  obtain ⟨y,hy,hy'⟩ := has_hit U (fun t => κ-(a+t)) (lt_of_le_of_lt (ok a ha) (by omega))
  let B := H.image (fun t => a+t)
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    exact mem_image.mpr ⟨x-a, hd x a hx ha,by abel⟩
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨_, add _ _ (add _ _ (hd _ _ hy' ha) (hd y a hy ha))
      (neg _ (add _ _ hi hj)), ?_⟩
    abel
  · exact (Nat.mul_le_mul_right _ (show B.card ≤ H.card from card_image_le)).trans
      (diff_size U κ d ok)
#print axioms miss_comp
#print axioms diff_iff
#print axioms has_hit
#print axioms diff_miss
#print axioms diff_size
#print axioms near_closure

theorem dense_recovery (X : Finset G) (κ : G) (d : ℕ)
    (large : 9*d < X.card)
    (few : (∑ x ∈ X, (miss X (fun t => κ-(x+t))).card) ≤ d^2) :
    ∃ B : Finset G, B.Nonempty ∧ Orchard.CompletionClosed κ B ∧
      (X \ B).card ≤ d ∧ B.card * (X.card-5*d) ≤ X.card^2 := by
  let m := fun x : G => (miss X (fun t => κ-(x+t))).card
  let U := X.filter (fun x => m x ≤ d)
  let R := X \ U
  have sub : U ⊆ X := filter_subset _ _
  have bad : R.card ≤ d := by
    have h : (∑ _x ∈ R, (d+1)) ≤ ∑ x ∈ R, m x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact Nat.lt_of_not_ge (fun hm => b (mem_filter.mpr ⟨a,hm⟩))
    have h' := sum_le_sum_of_subset (show R ⊆ X from sdiff_subset)
      (f := m)
    rw [sum_const,smul_eq_mul] at h
    have h2 : R.card * (d+1) ≤ d^2 := h.trans (h'.trans few)
    nlinarith
  have e : R.card + U.card = X.card := card_sdiff_add_card_eq_card sub
  have zu (x : G) (hx : x ∈ U) : (miss U (fun t => κ-(x+t))).card ≤ 2*d := by
    let f := fun t => κ-(x+t)
    let W := U.filter fun t => f t ∈ R
    have hw : W.card ≤ R.card :=
      card_le_card_of_injOn f (fun _ ht => (mem_filter.mp ht).2)
        (fun _ _ _ _ he => add_left_cancel (sub_right_injective he))
    have h : miss U f ⊆ miss X f ∪ W := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      by_cases c : f t ∈ X
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨a,mem_sdiff.mpr ⟨c,b⟩⟩))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨sub a,c⟩))
    have h1 : (miss X f).card ≤ d := (mem_filter.mp hx).2
    rw [two_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add h1 (hw.trans bad)))
  obtain ⟨B,ub,closed,sz⟩ := near_closure U κ (2*d) (by omega) zu
  refine ⟨B, (card_pos.mp (show 0 < U.card by omega)).mono ub, closed, ?_, ?_⟩
  · exact (card_le_card (sdiff_subset_sdiff (Subset.refl X) ub)).trans bad
  · exact (Nat.mul_le_mul_left B.card (show X.card-5*d ≤ U.card-2*(2*d) by omega)).trans
      (sz.trans (Nat.pow_le_pow_left (card_le_card sub) _))
#print axioms dense_recovery

end OrchardAudit86
