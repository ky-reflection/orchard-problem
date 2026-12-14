import Orchard.PairCount
import Orchard.SmoothUpper

/-!
# Real lines counted by labels in an abelian group

A model needs injectivity only on the specified subset of the plane.
Repeated labels give no licence to count an extra point on a line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {W : Finset Point} {p q r : Point}

/-- For a pair on an exact triple there is exactly one other point. -/
theorem third_point (hp : p ∈ W) (hq : q ∈ W) (hne : p ≠ q)
    (hl : line p q ∈ tripleLines W) :
    ∃ r ∈ W, r ≠ p ∧ r ≠ q ∧ r ∈ line p q ∧ pointsOn W (line p q) = {p,q,r} := by
  let T := pointsOn W (line p q)
  have hp' : p ∈ T := mem_pointsOn.mpr ⟨hp, left_mem_line _ _⟩
  have hq' : q ∈ T.erase p := mem_erase.mpr
    ⟨hne.symm, mem_pointsOn.mpr ⟨hq, right_mem_line _ _⟩⟩
  have hc : ((T.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hq', card_erase_of_mem hp']
    have : T.card = 3 := (mem_tripleLines.mp hl).2
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp hc
  have hr' : r ∈ (T.erase p).erase q := hr.symm ▸ mem_singleton_self _
  obtain ⟨hrq, h⟩ := mem_erase.mp hr'
  obtain ⟨hrp, h⟩ := mem_erase.mp h
  obtain ⟨hrW, hrl⟩ := mem_pointsOn.mp h
  refine ⟨r, hrW, hrp, hrq, hrl, ?_⟩
  rw [← hr, insert_erase hq', insert_erase hp']

variable {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}

structure GroupModel (W : Finset Point) (κ : G) (g : Point → G) : Prop where
  inj : Set.InjOn g ↑W
  rule : ∀ ⦃p q r⦄, p ∈ W → q ∈ W → r ∈ W → p ≠ q → r ≠ p → r ≠ q →
    (Collinear p q r ↔ κ - (g p + g q) = g r)

namespace GroupModel

variable (h : GroupModel W κ g)
include h

theorem restrict {U : Finset Point} (hu : U ⊆ W) : GroupModel U κ g where
  inj := h.inj.mono hu
  rule := fun _ _ _ hp hq hr => h.rule (hu hp) (hu hq) (hu hr)

theorem pointsOn_eq (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (he : κ - (g p + g q) = g r) :
    pointsOn W (line p q) = {p,q,r} := by
  ext t
  rw [mem_pointsOn]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨ht, hl⟩
    by_cases htp : t = p
    · exact Or.inl htp
    by_cases htq : t = q
    · exact Or.inr (Or.inl htq)
    exact Or.inr (Or.inr (h.inj ht hr (((h.rule hp hq ht hpq htp htq).mp hl).symm.trans he)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hp, left_mem_line _ _⟩
    · exact ⟨hq, right_mem_line _ _⟩
    · exact ⟨hr, (h.rule hp hq hr hpq hrp hrq).mpr he⟩

variable [DecidableEq G]

theorem card_labels : (W.image g).card = W.card := card_image_of_injOn h.inj

theorem triple_iff (hp : p ∈ W) (hq : q ∈ W) (hpq : p ≠ q) :
    line p q ∈ tripleLines W ↔ (g p, g q) ∈ completionPairs κ (W.image g) := by
  rw [mem_completionPairs]
  constructor
  · intro hl
    obtain ⟨r, hr, hrp, hrq, hc, _⟩ := third_point hp hq hpq hl
    have he := (h.rule hp hq hr hpq hrp hrq).mp hc
    exact ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq, mem_image.mpr ⟨r, hr, he.symm⟩,
      fun hh => hpq (h.inj hp hq hh), fun hh => hrp (h.inj hr hp (he.symm.trans hh)),
      fun hh => hrq (h.inj hr hq (he.symm.trans hh))⟩
  · rintro ⟨_, _, hm, _, h₁, h₂⟩
    obtain ⟨r, hr, he⟩ := mem_image.mp hm
    have hrp : r ≠ p := fun e => h₁ (he.symm.trans (congrArg g e))
    have hrq : r ≠ q := fun e => h₂ (he.symm.trans (congrArg g e))
    refine mem_tripleLines.mpr ⟨⟨p, q, hpq, rfl⟩, ?_⟩
    rw [h.pointsOn_eq hp hq hr hpq hrp hrq he.symm, card_insert_of_notMem
      (by simp [hpq, hrp.symm]), card_insert_of_notMem (by simp [hrq.symm]), card_singleton]

theorem count : 6 * triples W = (completionPairs κ (W.image g)).card := by
  rw [six_mul_triples]
  apply card_bij (fun x _ => (g x.1, g x.2))
  · rintro ⟨p,q⟩ hx
    obtain ⟨hp,hq,hpq,hl⟩ := mem_linePairs.mp hx
    exact (h.triple_iff hp hq hpq).mp hl
  · intro x hx y hy he
    obtain ⟨hp,hq,_⟩ := mem_linePairs.mp hx
    obtain ⟨hr,hs,_⟩ := mem_linePairs.mp hy
    exact Prod.ext (h.inj hp hr (congrArg Prod.fst he)) (h.inj hq hs (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hx
    obtain ⟨h₁,h₂,_,hne,_⟩ := mem_completionPairs.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (show x ∈ W.image g from h₁)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (show y ∈ W.image g from h₂)
    have hpq : p ≠ q := fun he => hne (congrArg g he)
    exact ⟨(p,q), mem_linePairs.mpr ⟨hp,hq,hpq,(h.triple_iff hp hq hpq).mpr hx⟩, rfl⟩

theorem upper (hm : 17 ≤ W.card)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    triples W ≤ formula W.card := by
  have hb := smooth_completionPairs_le κ (W.image g) (h.card_labels.symm ▸ hm) h₂ h₃
  rw [h.card_labels, ← h.count] at hb
  omega

end GroupModel
end Orchard

#print axioms Orchard.third_point
#print axioms Orchard.GroupModel.count
#print axioms Orchard.GroupModel.upper
