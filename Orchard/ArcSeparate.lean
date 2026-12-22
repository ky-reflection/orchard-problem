import Orchard.ArcContact
import Orchard.ArcAllowance

/-!
# Two first contacts on different partner strings

The distance h between the two mates grows by two per column.
Before the midpoint the first-contact bound is effective, and
after it the extension beyond the opposite string costs new labels.
One parity class suffices to sum the combined bound.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {n r m h x y A u T B k l i : ℕ}

theorem ArcWidth.across (hn : ArcWidth X P Q R δ n)
    (hx : Arm X P Q δ x) (hy : Arm X P R (-δ) y)
    (hr : ∀ t ≤ x, P + t • δ ≠ R) (ha : X.card ≤ A) :
    n = 0 ∨ (x+y+4 ≤ A ∧ 2*n+3 ≤ 2*x+y ∧ 2*n+2*(x+y)+3 ≤ 2*A+y) := by
  by_cases h₀ : n = 0
  · exact .inl h₀
  obtain ⟨a,b,hf,hb,he⟩ := hn h₀
  have := hf.two
  have := hf.before_row hx.ends
  have := hb.before_double hy.ends
  have := hf.room (hx.join hy hr)
  exact .inr (by omega)

private theorem separate_num
    (hn : n = 0 ∨ (x+y+4 ≤ A ∧ 2*n+3 ≤ 2*x+y ∧ 2*n+2*(x+y)+3 ≤ 2*A+y))
    (hr : r = 0 ∨ (y+x+4 ≤ A ∧ 2*r+3 ≤ 2*y+x ∧ 2*r+2*(y+x)+3 ≤ 2*A+x))
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hu : x+3 ≤ y+u) (hv : y+3 ≤ x+u) :
    clipValue T B n + clipValue T B r ≤ arcSeparate A u T B (x+y) := by
  unfold arcSeparate
  dsimp only
  split
  · apply Clip.pair <;> omega
  unfold clipValue
  omega

theorem arc_separate_pair (hn : ArcWidth X P Q R δ n) (hr : ArcWidth X P R Q δ r)
    (hx : Arm X P Q δ x) (hy : Arm X P R (-δ) y)
    (hr' : ∀ t ≤ x, P + t • δ ≠ R) (hq' : ∀ t ≤ y, P + t • (-δ) ≠ Q)
    (ha : X.card ≤ A) (hx' : 2 ≤ x) (hy' : 2 ≤ y)
    (hu : x+3 ≤ y+u) (hv : y+3 ≤ x+u) :
    clipValue T B n + clipValue T B r ≤ arcSeparate A u T B (x+y) := by
  exact separate_num (hn.across hx hy hr' ha)
    (hr.neg.across hy (by rwa [neg_neg]) hq' ha) hx' hy' hu hv

private theorem parity_sum (hh : h ≤ u+1) (ha : 2*m+u = A) {b : ℕ}
    (hb : h = 2*(h/2)+b) :
    ∑ i ∈ range m, arcSeparate A u T B (h + 2*i) ≤
      ((List.range (A/2+1)).map (fun i => arcSeparate A u T B (2*i+b))).sum := by
  let f := fun i => arcSeparate A u T B (2*i+b)
  have hs : (range m).image (fun i => h/2+i) ⊆ range (A/2+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    omega
  have hi : Set.InjOn (fun i => h/2+i) ↑(range m) := fun _ _ _ _ he => Nat.add_left_cancel he
  have hm := sum_le_sum_of_subset (f := f) hs
  rw [sum_image hi] at hm
  rw [← Clip.sum_range]
  apply le_trans _ hm
  apply sum_le_sum
  intro i _
  unfold f
  rw [show h+2*i=2*(h/2+i)+b by omega]

theorem arc_separate_sum (hh : h ≤ u+1) (ha : 2*m+u = A) :
    ∑ i ∈ range m, arcSeparate A u T B (h + 2*i) ≤ arcSplit A u T B := by
  by_cases he : h = 2*(h/2)+0
  · exact (parity_sum hh ha he).trans (le_max_left _ _)
  exact (parity_sum hh ha (by omega : h = 2*(h/2)+1)).trans (le_max_right _ _)

theorem arc_separate_reverse (hh : h ≤ u+1) (ha : 2*m+u = A) :
    ∑ i ∈ range m, arcSeparate A u T B (h + 2*(m-1-i)) ≤ arcSplit A u T B := by
  have hr := Clip.sum_reverse m fun i => arcSeparate A u T B (h+2*i)
  rw [← Clip.sum_range] at hr
  exact hr.le.trans (arc_separate_sum hh ha)

end Orchard.RealRows

#print axioms Orchard.RealRows.arc_separate_pair
#print axioms Orchard.RealRows.arc_separate_sum
#print axioms Orchard.RealRows.arc_separate_reverse
