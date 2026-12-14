import Orchard.BlockingWeights
import Orchard.Moments
import Orchard.DualPair

/-!
# No real arc with one fewer blockers than points

In every odd degree below the number of blockers the weighted
moment vanishes on every affine linear form. At a specified arc
point we can remove any two other points by multiplying by a
linear factor and decreasing the degree by one. Iterating this
operation contradicts the nonzero weight at the specified point.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small
open Dual

variable {I B : Finset Point} {f : Point → Point → Point} {u : Point → Point → ℝ}
  {p b : Point} {w : Point → ℝ} {d : ℕ}

theorem Ratios.odd_plane (h : Ratios I B f u) (hd : Odd d) (hb : b ∈ B)
    (x : V) (hx : Dual.val b x = 0) :
    moment I (fun p => weight I u p ^ d) d x = 0 := by
  let g (p : Point) (hp : p ∈ I) := Classical.choose (h.partner hp hb)
  have hg (p : Point) (hp : p ∈ I) : g p hp ∈ I ∧ p ≠ g p hp ∧ f p (g p hp) = b :=
    Classical.choose_spec (h.partner hp hb)
  unfold moment
  refine sum_involution g ?_ ?_ (fun p hp => (hg p hp).1) ?_
  · intro p hp
    obtain ⟨hq,hne,he⟩ := hg p hp
    have hy := h.cancellation hp hq hne (x := x) (he.symm ▸ hx)
    rw [← mul_pow,← mul_pow,eq_neg_of_add_eq_zero_left hy,hd.neg_pow,neg_add_cancel]
  · exact fun p hp _ => (hg p hp).2.1.symm
  intro p hp
  obtain ⟨hq,hne,he⟩ := hg p hp
  have hr := hg _ hq
  apply h.inject hq (mem_erase.mpr ⟨hr.2.1.symm,hr.1⟩) (mem_erase.mpr ⟨hne,hp⟩)
  rw [hr.2.2,h.swap hp hq hne,he]

def live (I : Finset Point) (p : Point) (w : Point → ℝ) :=
  (I.erase p).filter fun q => w q ≠ 0

theorem live_mul {y : V} : live I p (fun q => w q * Dual.val q y) ⊆ live I p w := by
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hq,left_ne_zero_of_mul he⟩

theorem ArcSet.remove_pair (h : ArcSet I) (hp : p ∈ I)
    (hc : (live I p w).card ≤ 2*(d+1)) :
    ∃ y : V, Dual.val p y ≠ 0 ∧ (live I p (fun q => w q * Dual.val q y)).card ≤ 2*d := by
  let H := live I p w
  by_cases ht : 1 < H.card
  · obtain ⟨q,hq,r,hr,hne⟩ := one_lt_card.mp ht
    obtain ⟨hqp,hq'⟩ := mem_erase.mp (mem_filter.mp hq).1
    obtain ⟨hrp,hr'⟩ := mem_erase.mp (mem_filter.mp hr).1
    refine ⟨cross q r,fun he => (h _ hq' _ hr' hne _ hp (cross_zero.mp he)).elim
      hqp.symm hrp.symm,?_⟩
    have hs : live I p (fun a => w a * Dual.val a (cross q r)) ⊆ (H.erase q).erase r := by
      intro a ha
      have hz := right_ne_zero_of_mul (mem_filter.mp ha).2
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,live_mul ha⟩⟩
      · rintro rfl
        exact hz (cross_zero.mpr (right_mem_line _ _))
      rintro rfl
      exact hz (cross_zero.mpr (left_mem_line _ _))
    have hk := card_le_card hs
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hr⟩),card_erase_of_mem hq] at hk
    change H.card ≤ _ at hc
    omega
  by_cases hn : H.Nonempty
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨hqp,_⟩ := mem_erase.mp (mem_filter.mp hq).1
    obtain ⟨y,hy,hp⟩ := transverse_singleton hqp.symm
    refine ⟨y,hp,?_⟩
    have hs : live I p (fun a => w a * Dual.val a y) ⊆ H.erase q := by
      intro a ha
      refine mem_erase.mpr ⟨?_,live_mul ha⟩
      rintro rfl
      exact right_ne_zero_of_mul (mem_filter.mp ha).2 (hy _ (mem_singleton_self _))
    have hk := card_le_card hs
    rw [card_erase_of_mem hq] at hk
    omega
  refine ⟨⟨0,0,1⟩,by simp [Dual.val],?_⟩
  apply (card_le_card live_mul).trans
  change H.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem ArcSet.force_zero (h : ArcSet I) (hp : p ∈ I)
    (hc : (live I p w).card ≤ 2*d) (hm : ∀ x, moment I w d x = 0) : w p = 0 := by
  induction d generalizing w with
  | zero =>
    have hz : live I p w = ∅ := card_eq_zero.mp (by omega)
    have he := hm ⟨0,0,1⟩
    simp only [moment,pow_zero,mul_one] at he
    rw [sum_eq_single_of_mem p hp] at he
    · exact he
    intro q hq hne
    by_contra hw
    have : q ∈ live I p w := mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hq⟩,hw⟩
    simp [hz] at this
  | succ d ih =>
    obtain ⟨y,hy,hc'⟩ := h.remove_pair hp hc
    exact (mul_eq_zero.mp (ih hc' (moment_step hm y))).resolve_right hy

theorem Blocking.impossible (h : Blocking I B f) (hb : 4 ≤ B.card) : False := by
  let d := 2*((B.card-2)/2)+1
  have hd : Odd d := ⟨_,rfl⟩
  have hlt : d < B.card := by unfold d; omega
  have hc : B.card ≤ 2*d := by unfold d; omega
  obtain ⟨u,hu⟩ := h.ratios
  have he := h.size
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < I.card by omega)
  have hn : (live I p (fun p => weight I u p ^ d)).card ≤ 2*d := by
    apply (card_filter_le _ _).trans
    rw [card_erase_of_mem hp]
    omega
  have hz := moment_of_planes hlt (fun b hb => hu.odd_plane hd hb)
  exact pow_ne_zero d (hu.weight_ne hp) (h.arc.force_zero hp hn hz)

end Orchard.Small

#print axioms Orchard.Small.Ratios.odd_plane
#print axioms Orchard.Small.ArcSet.force_zero
#print axioms Orchard.Small.Blocking.impossible
