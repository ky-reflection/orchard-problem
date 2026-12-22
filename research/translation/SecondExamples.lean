import research.translation.RealSubgroups
import Orchard.CycleCount

/-! Sharp real examples, including the two-component case. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic Lemniscate

theorem exists_delete {K : Type} [AddCommGroup K] [DecidableEq K] [Fintype K]
    (κ : K) (f : K → Pt curve) (hf : Function.Injective f)
    (hstep : ∀ x y, f (κ - (x+y)) = 0 - (f x + f y)) (h : K) :
    ∃ S : Finset Point, S.card+1 = Fintype.card K ∧
      6*triples S + 4*S.card + 6*eps κ h =
        S.card*S.card + 1 + 2*(flexes κ univ).card + 3*(fibre κ univ h).card := by
  obtain ⟨S,g,hm,ha⟩ := place_labels κ f hstep hf (univ.erase h)
  have hs : univ \ S.image g = {h} := by rw [ha]; ext; simp
  have he := erase_count (completionClosed_univ κ) (subset_univ _) hs
  rw [← hm.count,hm.card_labels] at he
  have hc := card_sdiff_add_card_eq_card (subset_univ (S.image g))
  rw [hs,card_singleton,hm.card_labels,card_univ] at hc
  exact ⟨S,by omega,he⟩

theorem cyclic_two (m : ℕ) [NeZero m] :
    (fibre 0 (univ : Finset (ZMod m)) 0).card = if m%2 = 0 then 2 else 1 := by
  have hm := NeZero.pos m
  have he (x : ZMod m) : x ∈ fibre 0 univ 0 ↔ x.val = 0 ∨ x.val+x.val = m := by
    simp only [fibre,mem_filter,mem_univ,true_and,zero_sub,neg_eq_zero]
    rw [← ZMod.natCast_zmod_val x]
    simp only [ZMod.val_natCast_of_lt x.val_lt,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    refine ⟨small_multiple x.val_lt,?_⟩
    rintro (h|h) <;> simp [h]
  split
  · let b : ZMod m := ↑(m/2)
    have hb : b.val = m/2 := ZMod.val_natCast_of_lt (by omega)
    have hne : b ≠ 0 := by rw [ne_eq,← (ZMod.val_injective m).eq_iff,hb,ZMod.val_zero]; omega
    have h : fibre 0 univ 0 = ({b,0} : Finset (ZMod m)) := by
      ext x
      rw [he,mem_insert,mem_singleton,← (ZMod.val_injective m).eq_iff,
        ← (ZMod.val_injective m).eq_iff (a := x) (b := 0),hb,ZMod.val_zero]
      omega
    simp [h,hne]
  · have h : fibre 0 univ 0 = ({0} : Finset (ZMod m)) := by
      ext x
      rw [he,mem_singleton,← (ZMod.val_injective m).eq_iff,ZMod.val_zero]
      omega
    simp [h]

theorem cyclic_three (m : ℕ) [NeZero m] :
    (flexes 0 (univ : Finset (ZMod m))).card = Nat.gcd 3 m := by
  rw [gcd_three,← card_cyclic_flexes]
  congr 1
  ext x
  simp

theorem shifted_two {K : Type} [AddCommGroup K] [DecidableEq K] [Fintype K] (z : K) :
    (fibre 0 univ (-(z+z))).card = (fibre 0 (univ : Finset K) 0).card := by
  have he : fibre 0 univ (-(z+z)) = (fibre 0 univ (0:K)).image (· + z) := by
    ext x
    simp only [fibre,mem_filter,mem_univ,true_and,zero_sub,neg_inj,mem_image,neg_eq_zero]
    constructor
    · intro h
      exact ⟨x-z,by linear_combination (norm := abel) h,sub_add_cancel _ _⟩
    rintro ⟨a,ha,rfl⟩
    linear_combination (norm := abel) ha
  rw [he,card_image_of_injective _ (add_left_injective z)]

def two (m : ℕ) := if m%2 = 0 then 2 else 1

theorem product_data (m k : ℕ) [NeZero m] [NeZero k] (hk : k=1 ∨ k=2) :
    (flexes 0 (univ : Finset (ZMod m × ZMod k))).card = Nat.gcd 3 m ∧
    (fibre 0 (univ : Finset (ZMod m × ZMod k)) 0).card = two m * k := by
  let K := ZMod m × ZMod k
  have h₃ : (flexes 0 (univ : Finset K)).card = Nat.gcd 3 m := by
    have hp : flexes 0 (univ : Finset K) =
        flexes 0 (univ : Finset (ZMod m)) ×ˢ flexes 0 (univ : Finset (ZMod k)) := by
      unfold K
      ext ⟨x,y⟩
      simp [Prod.ext_iff]
    rw [hp,card_product,cyclic_three,cyclic_three]
    rcases hk with rfl|rfl <;> simp [gcd_three]
  have h₂ : (fibre 0 (univ : Finset K) 0).card = two m * k := by
    have hp : fibre 0 (univ : Finset K) 0 =
        fibre 0 (univ : Finset (ZMod m)) 0 ×ˢ fibre 0 (univ : Finset (ZMod k)) 0 := by
      unfold K
      ext ⟨x,y⟩
      simp [fibre,Prod.ext_iff]
    rw [hp,card_product,cyclic_two,cyclic_two]
    rcases hk with rfl|rfl <;> rfl
  exact ⟨h₃,h₂⟩

theorem product_examples (m k : ℕ) [NeZero m] [NeZero k] (hm : 6 < m)
    (hk : k=1 ∨ k=2) (e : ℕ) (he : e=0 ∨ e=1) :
    ∃ S : Finset Point, S.card+1 = m*k ∧
      6*triples S + 4*S.card + 6*e =
        S.card*S.card + 1 + 2*Nat.gcd 3 m + 3*(two m * k) := by
  let K := ZMod m × ZMod k
  obtain ⟨h₃,h₂⟩ := product_data m k hk
  have aux : ∃ h : K, eps 0 h = e ∧ (fibre 0 univ h).card = two m * k := by
    rcases he with rfl|rfl
    · let z : K := (1,0)
      refine ⟨-(z+z),?_,(shifted_two z).trans h₂⟩
      apply ite_eq_right
      intro h
      have hh := congrArg Prod.fst h
      change 0 - (-((1:ZMod m)+1) + -(1+1)) = -(1+1) at hh
      have hx : ((6:ℕ) : ZMod m) = 0 := by push_cast; linear_combination hh
      have := Nat.le_of_dvd (by decide : 0 < 6) ((ZMod.natCast_eq_zero_iff _ _).mp hx)
      omega
    exact ⟨0,by simp [eps],h₂⟩
  obtain ⟨h,hε,hv⟩ := aux
  obtain ⟨f,hf⟩ := real_embedding m k hk
  obtain ⟨S,hs,ht⟩ := exists_delete 0 f hf (by intros; simp) h
  rw [hε,h₃,hv] at ht
  exact ⟨S,by simpa [Fintype.card_prod,ZMod.card] using hs,ht⟩

theorem attain (n : ℕ) (hn : 14 ≤ n) :
    ∃ S : Finset Point, S.card = n ∧ triples S = target n := by
  have h := scaled n (by omega)
  unfold bonus at h
  rw [gcd_three,gcd_four] at h
  by_cases hd : (n+1)%4 = 0
  · let m := (n+1)/2
    have he : m+m = n+1 := by unfold m; omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨S,hs,ht⟩ := product_examples m 2 (by omega) (.inr rfl) 0 (.inl rfl)
    have hs' : S.card = n := by omega
    rw [hs',gcd_three,two] at ht
    refine ⟨S,hs',?_⟩
    split_ifs at h ht <;> omega
  have : NeZero (n+1) := ⟨by omega⟩
  obtain ⟨S,hs,ht⟩ := product_examples (n+1) 1 (by omega) (.inl rfl) 0 (.inl rfl)
  have hs' : S.card = n := by omega
  rw [hs',gcd_three,two] at ht
  refine ⟨S,hs',?_⟩
  split_ifs at h ht <;> omega

theorem bonus_le (n : ℕ) : bonus n ≤ 19 := by
  rw [bonus,gcd_three,gcd_four]
  split_ifs <;> omega

theorem noncomplete_maximum (n : ℕ) (hn : 50000 ≤ n) :
    (∃ S : Finset Point, S.card = n ∧ Noncomplete S ∧ triples S = target n) ∧
    ∀ S : Finset Point, S.card = n → Noncomplete S →
      triples S ≤ target n ∧ (triples S = target n ↔ Optimal S) := by
  refine ⟨?_,fun S hs h => hs ▸ second_upper (S := S) (by omega) h⟩
  obtain ⟨S,hs,ht⟩ := attain n (by omega)
  refine ⟨S,hs,?_,ht⟩
  intro hc
  have hd := (Rigidity.classification (S := S) (by omega)).mpr hc
  have hp := pair_equation S
  rw [hs,Nat.mul_sub_one] at hp
  have := Nat.le_mul_self n
  have := scaled n (by omega)
  have := bonus_le n
  omega

#print axioms noncomplete_maximum

end Orchard.RealRows.Second
