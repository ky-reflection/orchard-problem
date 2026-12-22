import Orchard.GridWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Oriented readings of a short gap

Read each gap in both orders of its increasing roots. The ordered
pair of starting sites recovers the direction and the chosen order.
A fixed positive split of the cost is an intersection of the pencil
relation and one translate, and a short split cannot be a period.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.GridWalk

variable {G α : Type*} [AddCommGroup G] [DecidableEq α]
  {P : Finset G} {d : G → α} {m : α} {i a b : ℕ}

variable (p : GridWalk P d)

theorem different (h : 3*(a+b) < P.card) (he : a • p.step = b • p.step) : a=b := by
  have aux {x y : ℕ} (hl : 3*(x+y) < P.card) (hs : x • p.step = y • p.step) : y ≤ x := by
    by_contra! hn
    apply p.period (y-x) (by omega) (by omega)
    have hh := congrArg (fun n : ℕ => n • p.step) (Nat.sub_add_cancel hn.le)
    change (y-x+x) • p.step = y • p.step at hh
    rw [add_nsmul,hs] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  exact le_antisymm (aux (by omega) he.symm) (aux h he)

theorem no_period (ha : 0 < a) (h : 3*(a+b) < P.card) :
    ¬ (a • p.step = b • p.step ∧
      a • p.step + a • p.step + a • p.step = 0) := by
  rintro ⟨he,ht⟩
  have := p.different h he
  exact p.period (a+a+a) (by omega) (by omega) (by rw [add_nsmul,add_nsmul,ht])

def readings (i : ℕ) :=
  (p.gaps.filter fun m => p.cost m = i) ×ˢ (univ : Finset Bool)

def read (x : α × Bool) :=
  (p.jump x.1 x.2,p.site x.1 x.2,p.site x.1 (!x.2))

theorem read_inj (i : ℕ) : Set.InjOn p.read ↑(p.readings i) := by
  rintro ⟨m,b⟩ hm ⟨n,c⟩ hn he
  have h₁ := (mem_sdiff.mp (mem_filter.mp (mem_product.mp hm).1).1).1
  have h₂ := (mem_sdiff.mp (mem_filter.mp (mem_product.mp hn).1).1).1
  have h₃ : p.site m b = p.site n c := congrArg (fun x => x.2.1) he
  have hmn : m=n := (p.point _ h₁ b).2.symm.trans
    ((congrArg d h₃).trans (p.point _ h₂ c).2)
  subst n
  exact Prod.ext rfl ((p.point_iff h₁).mp h₃)

variable [DecidableEq G]

def options (i : ℕ) :=
  (Ico 1 i).biUnion fun a =>
    (gridOverlap P d (a • p.step) ((i-a) • p.step)).image (fun x => (a,x))

theorem read_maps (i : ℕ) : Set.MapsTo p.read ↑(p.readings i) ↑(p.options i) := by
  rintro ⟨m,b⟩ hm
  obtain ⟨hm,hj⟩ := mem_filter.mp (mem_product.mp hm).1
  change p.cost m = i at hj
  have h₁ := p.positive m hm b
  have h₂ := p.positive m hm (!b)
  have h₃ : p.jump m b + p.jump m (!b) = i := by
    cases b
    · exact hj
    exact (Nat.add_comm _ _).trans hj
  refine mem_biUnion.mpr ⟨p.jump m b,mem_Ico.mpr ⟨h₁,by omega⟩,
    mem_image.mpr ⟨(p.site m b,p.site m (!b)),?_,rfl⟩⟩
  refine mem_filter.mpr ⟨p.pair_mem (mem_sdiff.mp hm).1 b,?_⟩
  change (p.site m b+p.jump m b • p.step,p.site m (!b)+(i-p.jump m b) • p.step) ∈ _
  rw [show i-p.jump m b = p.jump m (!b) by omega,
    ← p.advance _ hm b,← p.advance _ hm (!b)]
  exact p.pair_mem (p.next_mem _ hm) b

theorem options_card (hr : GridIntersections P d) (h : 3*i < P.card) :
    (p.options i).card ≤ (i-1)*6 := by
  apply le_trans card_biUnion_le
  have he : (Ico 1 i).card = i-1 := Nat.card_Ico _ _
  rw [← he]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  exact card_image_le.trans (hr _ _ (p.no_period ha (by omega)))

theorem gap_bound (hr : GridIntersections P d) (h : 3*i < P.card) :
    (p.gaps.filter fun m => p.cost m = i).card ≤ 3*(i-1) := by
  have hh := (card_le_card_of_injOn p.read (p.read_maps i) (p.read_inj i)).trans
    (p.options_card hr h)
  rw [readings,card_product,card_univ,Fintype.card_bool] at hh
  omega

end Orchard.GridWalk

#print axioms Orchard.GridWalk.no_period
#print axioms Orchard.GridWalk.read_inj
#print axioms Orchard.GridWalk.read_maps
#print axioms Orchard.GridWalk.gap_bound
