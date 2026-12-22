import research.translation.RealDivision
import research.translation.SecondUpper

/-! Cyclic and two-component subgroups on a single fixed real cubic. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic Lemniscate

theorem small_multiple {m i : ℕ} (hi : i < m) (hd : m ∣ i+i) :
    i = 0 ∨ i+i = m := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : 2 ≤ k
  · have := Nat.mul_le_mul_left m h
    omega
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp at hk <;> omega

def cyclicMap {m : ℕ} [NeZero m] (P : Pt curve) (ho : addOrderOf P = m) :
    ZMod m →+ Pt curve :=
  AddMonoidHom.mk' (fun i => i.val • P) (by
    intro x y
    rw [← add_smul,nsmul_eq_nsmul_iff_modEq,ho,ZMod.val_add]
    exact Nat.mod_modEq _ _)

theorem cyclic_inj {m : ℕ} [NeZero m] {P : Pt curve} (ho : addOrderOf P = m) :
    Function.Injective (cyclicMap P ho) := by
  intro x y he
  change x.val • P = y.val • P at he
  rw [nsmul_eq_nsmul_iff_modEq,ho] at he
  exact ZMod.val_injective m (he.eq_of_lt_of_lt x.val_lt y.val_lt)

theorem arc_embedding (m : ℕ) [NeZero m] :
    ∃ f : ZMod m →+ Pt curve, Function.Injective f ∧ ∀ i, f i ≠ R := by
  obtain ⟨P,ho,hT⟩ := real_order m (NeZero.pos _)
  have hd : addOrderOf ((2:ℕ) • P) = m := by
    rw [addOrderOf_nsmul' P (by decide : 2 ≠ (0:ℕ)),ho,Nat.gcd_mul_right_left]
    omega
  refine ⟨_,cyclic_inj hd,?_⟩
  intro i he
  change i.val • (2:ℕ) • P = R at he
  have h : m ∣ i.val + i.val := by
    conv => lhs; rw [← hd]
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,add_smul,he,← two_nsmul,R_two]
  rcases small_multiple i.val_lt h with h|h
  · rw [h,zero_smul] at he
    exact R_ne he.symm
  apply RT
  rw [← he,← mul_smul,show i.val*2 = m by omega,hT]

theorem real_embedding (m k : ℕ) [NeZero m] [NeZero k] (hk : k = 1 ∨ k = 2) :
    ∃ f : (ZMod m × ZMod k) →+ Pt curve, Function.Injective f := by
  obtain ⟨f,hf,hr⟩ := arc_embedding m
  have aux : ∃ g : ZMod k →+ Pt curve, Function.Injective g ∧
      ∀ j, g j = 0 ∨ g j = R := by
    rcases hk with rfl|rfl
    · exact ⟨0,fun _ _ _ => Subsingleton.elim _ _,fun _ => .inl rfl⟩
    have ho : addOrderOf R = 2 := (addOrderOf_eq_iff (by decide : 0 < 2)).mpr
      ⟨R_two,fun j hj hj' => by rw [show j = 1 by omega,one_smul]; exact R_ne⟩
    refine ⟨_,cyclic_inj ho,fun j => ?_⟩
    have := j.val_lt
    change j.val • R = 0 ∨ j.val • R = R
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h|h <;> simp [h]
  obtain ⟨g,hg,ht⟩ := aux
  refine ⟨f.coprod g,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change f a + g b = f c + g d at he
  have eq : f (a-c) = g (d-b) := by rw [map_sub,map_sub]; linear_combination (norm := abel) he
  rcases ht (d-b) with h|h
  · have he' : d = b := sub_eq_zero.mp (hg (h.trans (map_zero g).symm))
    subst d
    exact Prod.ext (hf (add_right_cancel he)) rfl
  exact (hr _ (eq.trans h)).elim

-- Realise the finite labels in an affine chart chosen after the deletion.
theorem labels_in_chart {K : Type} [AddCommGroup K] [DecidableEq K] (κ : K) (f : K → Pt curve)
    (hstep : ∀ x y, f (κ - (x+y)) = 0 - (f x + f y))
    (hf : Function.Injective f) (A : Finset K) {r s : ℝ}
    (ht : ∀ x ∈ A.image f, x.rep.den r s ≠ 0) :
    ∃ g : Point → K, GroupModel ((A.image f).image (place r s)) κ g ∧ ((A.image f).image (place r s)).image g = A := by
  let B := A.image f
  let S := B.image (place r s)
  let l := readLabel O B r s
  have hm : GroupModel S (0 : Pt curve) l := by
    have h := placed_model ht O (medial curve)
    rw [flex] at h
    exact h
  have hl : S.image l = A.image f := placed_full ht O
  let g := Function.invFun f ∘ l
  have hi (x : Point) (hx : x ∈ S) : f (g x) = l x := by
    obtain ⟨u,_,hu⟩ := mem_image.mp (hl ▸ mem_image_of_mem l hx : l x ∈ A.image f)
    exact Function.invFun_eq ⟨u,hu⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x hx y hy he
    exact hm.inj hx hy (by rw [← hi x hx,← hi y hy,he])
  · intro x y z hx hy hz hxy hzx hzy
    rw [hm.rule hx hy hz hxy hzx hzy,← hf.eq_iff (a := κ - (g x + g y)),hstep,hi x hx,hi y hy,hi z hz]
  · apply Finset.image_injective hf
    rw [image_image]
    exact (image_congr hi).trans hl

theorem place_labels {K : Type} [AddCommGroup K] [DecidableEq K] (κ : K) (f : K → Pt curve)
    (hstep : ∀ x y, f (κ - (x+y)) = 0 - (f x + f y))
    (hf : Function.Injective f) (A : Finset K) :
    ∃ (S : Finset Point) (g : Point → K), GroupModel S κ g ∧ S.image g = A := by
  obtain ⟨r,s,_,ht⟩ := restore_common_chart ∅ (A.image f)
  exact ⟨_,labels_in_chart κ f hstep hf A ht⟩

#print axioms real_embedding
#print axioms place_labels
end Orchard.RealRows.Second
