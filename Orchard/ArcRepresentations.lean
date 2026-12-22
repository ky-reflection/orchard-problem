import Orchard.ArcCoset

/-!
# Directed representations of a translation

The two ends charge the same excess-degree budget separately. Every
light translation has enough representations to make one double charge
small. Parity is used before dividing by the number of representations.
-/

namespace Orchard

open Finset OrchardFibre

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {w : Frame} {κ p : G} {A : Finset G} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ} {H : AddSubgroup G}

def arcSources (A : Finset G) (g : G) := A.filter fun x => x + g ∈ A

@[simp] theorem mem_arcSources {x g : G} :
    x ∈ arcSources A g ↔ x ∈ A ∧ x+g ∈ A := mem_filter

theorem card_arcSources (A : Finset G) (g : G) :
    (arcSources A g).card + (lostBy A g).card = A.card := card_filter_add_card_filter_not _

theorem rep_mem_core (ho : (A \ arcCore A H p).card ≤ 1)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A) (hg : y-x ∈ H) (hne : y ≠ x) :
    x ∈ arcCore A H p ∧ y ∈ arcCore A H p := by
  have he : x-p ∈ H ↔ y-p ∈ H := by
    constructor
    · intro hm
      simpa only [sub_add_sub_cancel] using H.add_mem hg hm
    · intro hm
      rw [show x-p = y-p-(y-x) by abel]
      exact H.sub_mem hm hg
  by_cases hm : x-p ∈ H
  · exact ⟨mem_arcCore.mpr ⟨hx, hm⟩, mem_arcCore.mpr ⟨hy, he.mp hm⟩⟩
  exact (hne (card_le_one.mp ho y (mem_sdiff.mpr ⟨hy, fun hh => hm (he.mpr (mem_arcCore.mp hh).2)⟩)
    x (mem_sdiff.mpr ⟨hx, fun hh => hm (mem_arcCore.mp hh).2⟩))).elim

namespace ArcBudget

theorem parity_excess (h : ArcBudget w κ A k D degree) {x : G} (hx : x ∈ A) :
    0 ≤ (degree x - w.ep)/2 ∧ degree x = w.ep + 2*((degree x - w.ep)/2) := by
  have := h.parity x hx
  have := h.mandatory hx
  omega

theorem rep_exists (h : ArcBudget w κ A k D degree) (hw : w.Ready) {g : G}
    (hg : ((lostBy A g).card : ℤ) ≤ w.M) :
    ∃ x ∈ arcSources A g, degree x + degree (x+g) ≤ 2*w.ep + 2*((w.G-w.m*w.ep)/w.a) := by
  let X := arcSources A g
  let Y := X.image fun x => x+g
  let e := fun x => (degree x - w.ep)/2
  have hx : X ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_arcSources.mp hx).2
  have hi : Function.Injective (fun x : G => x+g) := fun _ _ he => add_right_cancel he
  have hn (x : G) (hm : x ∈ A) : 0 ≤ e x := (h.parity_excess hm).1
  have hu : 2 * ∑ x ∈ A, e x ≤ w.G - w.m*w.ep := by
    have he : ∑ x ∈ A, degree x = ∑ x ∈ A, (w.ep+2*e x) :=
      sum_congr rfl fun _ hm => (h.parity_excess hm).2
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, h.size] at he
    linarith only [h.total, he]
  have hf : ∑ x ∈ X, (e x + e (x+g)) ≤ w.G - w.m*w.ep := by
    rw [sum_add_distrib, ← sum_image hi.injOn]
    apply le_trans _ hu
    rw [two_mul]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg hx fun i hm _ => hn i hm)
      (sum_le_sum_of_subset_of_nonneg hy fun i hm _ => hn i hm)
  have ha : w.a ≤ (X.card : ℤ) := by
    have hc := card_arcSources A g
    have := h.size
    unfold Frame.a X
    omega
  obtain ⟨_, _, _, _, _, _, _, ha', _⟩ := hw
  have hxa : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hxm, hm⟩ := exists_min_image X (fun x => e x + e (x+g)) hxa
  obtain ⟨hx₀, hy₀⟩ := mem_arcSources.mp hxm
  have hl : e x + e (x+g) ≤ (w.G-w.m*w.ep)/w.a := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0 < w.a)).mpr
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right ha (add_nonneg (hn _ hx₀) (hn _ hy₀)))
    have := sum_le_sum (s := X) hm
    rw [sum_const, nsmul_eq_mul] at this
    exact this.trans hf
  refine ⟨x, hxm, ?_⟩
  rw [(h.parity_excess hx₀).2, (h.parity_excess hy₀).2]
  unfold e at hl
  omega

theorem light_difference (h : ArcBudget w κ A k D degree) (hw : w.Ready)
    {x y : G} (hx : x ∈ arcPivots w κ A) (hy : y ∈ arcPivots w κ A) :
    ((lostBy A (y-x)).card : ℤ) ≤ w.M := by
  rcases h.gap hw (y-x) with hl | hl
  · exact hl
  have := card_lostBy_sub_le_rows κ A x y
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  obtain ⟨_, _, _, hh, _⟩ := hw
  omega

theorem pivot_rep (h : ArcBudget w κ A k D degree) (hw : w.Ready)
    (hp : arcPivots w κ A ⊆ arcCore A H p)
    {x y : G} (hx : x ∈ arcPivots w κ A) (hy : y ∈ arcPivots w κ A) (hne : y ≠ x) :
    ∃ z ∈ arcCore A H p, ∃ t ∈ arcCore A H p, y-x = t-z ∧
      degree z + degree t ≤ 2*w.ep + 2*((w.G-w.m*w.ep)/w.a) := by
  obtain ⟨z, hz, hdeg⟩ := h.rep_exists hw (h.light_difference hw hx hy)
  have he : z + (y-x) - z = y-x := by abel
  have hg : y-x ∈ H := by
    rw [show y-x = (y-p)-(x-p) by abel]
    exact H.sub_mem (mem_arcCore.mp (hp hy)).2 (mem_arcCore.mp (hp hx)).2
  obtain ⟨hz₁, hz₂⟩ := mem_arcSources.mp hz
  obtain ⟨hz', ht'⟩ := rep_mem_core (h.core_outside hw hp) hz₁ hz₂ (by rw [he]; exact hg)
    (fun h => hne (sub_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h))))
  exact ⟨_, hz', _, ht', he.symm, hdeg⟩

end ArcBudget
end Orchard

#print axioms Orchard.rep_mem_core
#print axioms Orchard.ArcBudget.rep_exists
#print axioms Orchard.ArcBudget.light_difference
#print axioms Orchard.ArcBudget.pivot_rep
