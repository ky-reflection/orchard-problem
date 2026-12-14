import Orchard.IsolatedArc

/-!
# Equality in the isolated-point bound

If exactly half the other points are ordinary-line blockers of an
arc, the pencil from each arc point bijects the other arc points
with the blockers. Each blocker in turn pairs the whole arc.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small

structure Blocking (I B : Finset Point) (f : Point → Point → Point) : Prop where
  arc : ArcSet I
  disjoint : Disjoint I B
  size : B.card + 1 = I.card
  belongs : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → f p q ∈ B
  aligned : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → f p q ∈ line p q
  unique : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → ∀ b ∈ B, b ∈ line p q → b = f p q

variable {S I B : Finset Point} {p q r b : Point} {f : Point → Point → Point}

theorem isolated_blocking (ha : ArcSet (isolated S))
    (hc : S.card + 1 = 2*(isolated S).card) :
    ∃ f, Blocking (isolated S) (S \ isolated S) f := by
  let I := isolated S
  let B := S \ I
  let F (p q : Point) := ((pointsOn S (line p q)).erase p).erase q
  have hs : I ⊆ S := filter_subset _ _
  have hf (p q : Point) : ∃ b, p ∈ I → q ∈ I → p ≠ q → F p q = {b} := by
    by_cases h : p ∈ I ∧ q ∈ I ∧ p ≠ q
    · obtain ⟨hp,hq,hne⟩ := h
      have hp' : p ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hs hp,left_mem_line _ _⟩
      have hq' : q ∈ (pointsOn S (line p q)).erase p :=
        mem_erase.mpr ⟨hne.symm,mem_pointsOn.mpr ⟨hs hq,right_mem_line _ _⟩⟩
      have he : (F p q).card = 1 := by
        rw [show F p q = _ from rfl,card_erase_of_mem hq',card_erase_of_mem hp',
          (mem_tripleLines.mp (isolated_line hp (hs hq) hne)).2]
      obtain ⟨b,hb⟩ := card_eq_one.mp he
      exact ⟨b,fun _ _ _ => hb⟩
    exact ⟨p,fun hp hq hne => False.elim (h ⟨hp,hq,hne⟩)⟩
  choose f hf using hf
  have hm (p : Point) (hp : p ∈ I) (q : Point) (hq : q ∈ I) (hne : p ≠ q) :
      f p q ∈ B ∧ f p q ∈ line p q := by
    have he : f p q ∈ F p q := by rw [hf p q hp hq hne]; simp
    obtain ⟨h₁,he⟩ := mem_erase.mp he
    obtain ⟨h₂,he⟩ := mem_erase.mp he
    obtain ⟨hs,hl⟩ := mem_pointsOn.mp he
    exact ⟨mem_sdiff.mpr ⟨hs,fun hi => (ha _ hp _ hq hne _ hi hl).elim h₂ h₁⟩,hl⟩
  refine ⟨f,ha,?_,?_,fun p hp q hq hne => (hm p hp q hq hne).1,
    fun p hp q hq hne => (hm p hp q hq hne).2,?_⟩
  · exact disjoint_left.mpr fun _ hp hb => (mem_sdiff.mp hb).2 hp
  · have := card_sdiff_add_card_eq_card hs
    unfold I at this
    omega
  intro p hp q hq hne b hb hl
  obtain ⟨hs,hb⟩ := mem_sdiff.mp hb
  have he : b ∈ F p q := mem_erase.mpr ⟨fun e => hb (e.symm ▸ hq),
    mem_erase.mpr ⟨fun e => hb (e.symm ▸ hp),mem_pointsOn.mpr ⟨hs,hl⟩⟩⟩
  rwa [hf p q hp hq hne,mem_singleton] at he

namespace Blocking
open KM
variable (h : Blocking I B f)
include h

theorem apart (hp : p ∈ I) (hb : b ∈ B) : p ≠ b :=
  fun e => disjoint_left.mp h.disjoint hp (e.symm ▸ hb)

theorem swap (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) : f q p = f p q := by
  apply h.unique _ hp _ hq hne _ (h.belongs _ hq _ hp hne.symm)
  rw [← flipped_line hne]
  exact h.aligned _ hq _ hp hne.symm

theorem inject (hp : p ∈ I) : Set.InjOn (f p) ↑(I.erase p) := by
  intro q hq r hr he
  apply h.arc.pencil_injective hp hq hr
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have hu := h.aligned _ hp _ hq hqp.symm
  have hv := h.aligned _ hp _ hr hrp.symm
  have hb := h.apart hp (h.belongs _ hp _ hq hqp.symm)
  rw [← he] at hv
  exact (line_unique (l := line p q) ⟨_,_,hqp.symm,rfl⟩ (left_mem_line _ _) hu hb).trans
    (line_unique (l := line p r) ⟨_,_,hrp.symm,rfl⟩ (left_mem_line _ _) hv hb).symm

theorem pencil (hp : p ∈ I) : (I.erase p).image (f p) = B := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact h.belongs _ hp _ hq hne.symm
  rw [card_image_iff.mpr (h.inject hp),card_erase_of_mem hp]
  have := h.size
  omega

theorem remaining (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    ((I.erase p).erase q).image (f p) = B.erase (f p q) := by
  have hq' : q ∈ I.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
  rw [← h.pencil hp]
  refine Subset.antisymm ?_ (erase_image_subset_image_erase _ _ _)
  intro b hb
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
  obtain ⟨he,hr⟩ := mem_erase.mp hr
  exact mem_erase.mpr ⟨fun h' => he (h.inject hp hr hq' h'),mem_image_of_mem _ hr⟩

theorem partner (hp : p ∈ I) (hb : b ∈ B) : ∃ q ∈ I, p ≠ q ∧ f p q = b := by
  rw [← h.pencil hp] at hb
  obtain ⟨q,hq,e⟩ := mem_image.mp hb
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact ⟨q,hq,hne.symm,e⟩

end Blocking
end Orchard.Small

#print axioms Orchard.Small.isolated_blocking
#print axioms Orchard.Small.Blocking.pencil
#print axioms Orchard.Small.Blocking.partner
