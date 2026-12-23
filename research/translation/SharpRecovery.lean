import research.translation.HalfOverlap
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}

/-- Asymmetric error budgets suffice. Only points retained by both
models from the actual observation are used to identify the cubic. -/
theorem joint_recovery (hn : 27 ≤ S.card) (p : Parent H) (q : Parent K)
    (u : edits S H + 2*edits S K < S.card)
    (v : edits S K + 2*edits S H < S.card) : H = K := by
  let X := retained S H ∩ retained S K
  have h1 := outside_count S H
  have h2 := outside_count S K
  have bound := card_le_card (union_subset (retained_subset S H) (retained_subset S K))
  have le := card_union_add_card_inter (retained S H) (retained S K)
  have count (P : Finset Homogeneous) :
      (P \ S.image lift).card + (retained S P).card = P.card := by
    have e := card_sdiff_add_card_inter P (S.image lift)
    rw [inter_comm,← retained_image,card_image_of_injective _
      (show Function.Injective lift from fun _ _ h =>
        Prod.ext (congrArg Homogeneous.x h) (congrArg Homogeneous.y h))] at e
    exact e
  have sub (P : Finset Homogeneous) (e : X ⊆ retained S P) : X.image lift ⊆ P := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (e hx)).2
  have a := sub H inter_subset_left
  have b := sub K inter_subset_right
  rw [edits_eq,edits_eq] at u v
  have s : 10 ≤ X.card := by unfold X; omega
  exact Subset.antisymm (majority_subset p q X a b s (by have := count H; unfold X; omega))
    (majority_subset q p X b a s (by have := count K; unfold X; omega))

theorem third_radius (hn : 27 ≤ S.card) (p : Parent H) (q : Parent K)
    (u : 3*edits S H < S.card) (v : 3*edits S K < S.card) : H = K :=
  joint_recovery hn p q (by omega) (by omega)

/-- Equivalently d(S,K) ≥ (n - d(S,H))/2, with no defect condition. -/
theorem half_separation (hn : 27 ≤ S.card) (p : Parent H) (q : Parent K)
    (u : 3*edits S H ≤ S.card) (ne : K ≠ H) :
    S.card ≤ edits S H + 2*edits S K := by
  by_contra! bad
  exact ne (joint_recovery hn q p (by omega) bad)

theorem NearParent.half (h : NearParent S H) (hn : 60000^3 ≤ S.card)
    (hr : InRange S) (q : Parent K) (ne : K ≠ H) :
    S.card ≤ 2*(edits S K + 627*budget S) := by
  have k := h.2
  have sz := canonical_size hn hr
  have := half_separation (by omega : 27 ≤ S.card) h.1 q (by omega) ne
  omega

theorem sharp_canonical :
    ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card → InRange S →
      ∃ H, NearParent S H ∧ ∀ K, Parent K → K ≠ H →
        S.card ≤ 2*(edits S K + 627*budget S) := by
  obtain ⟨N,c⟩ := theorem_C_plus
  refine ⟨max N (60000^3),fun S hn hr => ?_⟩
  obtain ⟨H,h,_⟩ := (c S ((le_max_left _ _).trans hn) hr).1
  exact ⟨H,h,fun _ => h.half ((le_max_right _ _).trans hn) hr⟩
#print axioms sharp_canonical

end Orchard.RealRows.TheoremC
