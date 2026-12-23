import research.translation.SharpRecovery
import research.translation.RealSubgroups
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}

namespace Nested
open Lemniscate
open scoped Lemniscate

theorem affine (p : Pt curve) (h : p ≠ 0) : p.rep.z = 1 := by
  rcases p.normal with e|⟨e,d⟩
  · exact e
  have z := p.zero
  simp [curve,value,eqn,e] at z
  have x : p.rep.x = 0 := by
    by_contra n
    simp [n] at z
  have y := (d.resolve_left (by simp [x])).2
  exact (h (show p = O from Pt.ext (Homogeneous.ext x y e))).elim

theorem shifted (m : ℕ) [NeZero m] (cop : Nat.Coprime 3 m) :
    ∃ f : ZMod m × ZMod 2 → Pt curve, Function.Injective f ∧
      (∀ x, (f x).rep.z = 1) ∧ ∀ x y, star (f x) (f y) = f (-(x+y)) := by
  obtain ⟨g,inj⟩ := Second.real_embedding (3*m) 2 (.inr rfl)
  let e := (ZMod.chineseRemainder cop).symm
  let c : ZMod m × ZMod 2 → ZMod (3*m) × ZMod 2 := fun x => (e (1,x.1),x.2)
  refine ⟨fun x => g (c x),fun x y eq => ?_,fun x => affine _ ?_,?_⟩
  · have h := inj eq
    have k := congrArg Prod.snd h
    have l := e.injective (congrArg Prod.fst h)
    exact Prod.ext (congrArg Prod.snd l) k
  · intro eq
    have h : c x = 0 := inj (eq.trans (map_zero g).symm)
    have he : e (1,x.1) = e 0 := (congrArg Prod.fst h).trans (map_zero e).symm
    exact one_ne_zero (congrArg Prod.fst (e.injective he) : (1 : ZMod 3) = 0)
  intro x y
  have a : c (-(x+y)) = -(c x + c y) := by
    apply Prod.ext
    · change e (1,-(x.1+y.1)) = -(e (1,x.1) + e (1,y.1))
      rw [← map_add,← map_neg]
      exact congrArg e (Prod.ext (by decide : (1 : ZMod 3) = -(1+1)) rfl)
    rfl
  dsimp only
  rw [Lemniscate.star_neg,a,map_neg,map_add]

def plain (p : Pt curve) : Point := (p.rep.x,p.rep.y)

theorem realize {G : Type} [AddCommGroup G] (f : G → Pt curve)
    (inj : Function.Injective f) (fin : ∀ x, (f x).rep.z = 1)
    (st : ∀ x y, star (f x) (f y) = f (-(x+y))) (A : Finset G) (ha : A.Nonempty)
    (cl : ∀ x ∈ A, ∀ y ∈ A, -(x+y) ∈ A) :
    (A.image (plain ∘ f)).card = A.card ∧ Parent ((A.image (plain ∘ f)).image lift) := by
  have eq (x) : lift (plain (f x)) = (f x).rep := Homogeneous.ext rfl rfl (fin x).symm
  constructor
  · apply card_image_of_injective
    intro x y e
    exact inj (Pt.ext ((eq x).symm.trans ((congrArg lift e).trans (eq y))))
  apply (parent_iff _).mpr
  refine ⟨curve,A.image f,ha.image _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [st]
    exact mem_image_of_mem _ (cl _ ha _ hb)
  rw [image_image,image_image]
  exact image_congr fun x _ => eq x

theorem nested (m : ℕ) [NeZero m] (cop : Nat.Coprime 3 m) :
    ∃ A B : Finset Point, A ⊆ B ∧ A.card = m ∧ B.card = 2*m ∧
      Parent (A.image lift) ∧ Parent (B.image lift) := by
  obtain ⟨f,inj,fin,st⟩ := shifted m cop
  let U := (univ : Finset (ZMod m)) ×ˢ ({0} : Finset (ZMod 2))
  have u : U.Nonempty := ⟨(0,0),by simp [U]⟩
  obtain ⟨a,p⟩ := realize f inj fin st U u (by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy
    simp [U] at hx hy ⊢
    subst i; subst j; simp)
  obtain ⟨b,q⟩ := realize f inj fin st univ univ_nonempty (by simp)
  exact ⟨_,_,image_mono _ (subset_univ _),by simpa [U,ZMod.card] using a,
    by simpa [Fintype.card_prod,ZMod.card,mul_comm] using b,p,q⟩


theorem lift_card (A : Finset Point) : (A.image lift).card = A.card :=
  card_image_of_injective _ (fun _ _ e =>
    Prod.ext (congrArg Homogeneous.x e) (congrArg Homogeneous.y e))

theorem nested_edits {A B : Finset Point} (s : A ⊆ B) :
    edits A (B.image lift) + A.card = B.card ∧
    edits B (A.image lift) + A.card = B.card := by
  have h : A.image lift ⊆ B.image lift := image_mono _ s
  have e := card_sdiff_add_card_eq_card h
  rw [lift_card,lift_card] at e
  simp only [edits_eq,sdiff_eq_empty_iff_subset.mpr h,card_empty,zero_add,add_zero,e,and_self]

/-- Arbitrarily large affine examples on y² = x³ - x. The larger
parent itself witnesses the half bound. The midpoint admits two
parents at exactly one third of its observed size. -/
theorem sharp_examples (N : ℕ) :
    ∃ A B S : Finset Point, N ≤ S.card ∧ N ≤ B.card ∧ A ⊆ S ∧ S ⊆ B ∧
      Parent (A.image lift) ∧ Parent (B.image lift) ∧ A.image lift ≠ B.image lift ∧
      3*edits S (A.image lift) = S.card ∧ 3*edits S (B.image lift) = S.card ∧
      edits B (B.image lift) = 0 ∧ defects B ≤ B.card ∧
      2*edits B (A.image lift) = B.card := by
  let m := 6*N+2
  have : NeZero m := ⟨by unfold m; omega⟩
  have cop : Nat.Coprime 3 m := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,
      show m%3 = 2 by unfold m; omega]
    decide
  obtain ⟨A,B,ab,a,b,p,q⟩ := nested m cop
  have r := card_sdiff_add_card_eq_card ab
  obtain ⟨E,hE,k⟩ := exists_subset_card_eq (show 3*N+1 ≤ (B \ A).card by unfold m at *; omega)
  have dis : Disjoint A E := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (hE y)).2 x
  let S := A ∪ E
  have s : A ⊆ S := subset_union_left
  have t : S ⊆ B := union_subset ab (hE.trans sdiff_subset)
  have h : S.card = A.card + E.card := card_union_of_disjoint dis
  have ne : A.image lift ≠ B.image lift := by
    intro e
    have := congrArg card e
    rw [lift_card,lift_card] at this
    unfold m at *
    omega
  have z : edits B (B.image lift) = 0 := by simp [edits]
  have d := edit_bound B q
  rw [z,mul_zero,add_zero] at d
  have u := (nested_edits s).2
  have v := (nested_edits t).1
  have w := (nested_edits ab).2
  unfold m at *
  exact ⟨A,B,S,by omega,by omega,s,t,p,q,ne,by omega,by omega,z,d,by omega⟩

#print axioms sharp_examples

end Nested

end Orchard.RealRows.TheoremC
