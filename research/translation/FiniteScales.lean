import research.translation.ScaleCells
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

variable {m Q : ℕ} {a b : ℝ}

def meshSize (m k : ℕ) : ℝ := 2^k/(m:ℝ)

def layer (m Q k j : ℕ) (d : ℝ) :=
  let w := (widthFactor Q:ℝ)
  let r := meshSize m k
  if j = 2*widthFactor Q then d*m < 1 else
    r ≤ d ∧ j*r ≤ d*w ∧ d*w < (j+1:ℝ)*r

theorem factor_pos (p : 0 < Q) : 0 < widthFactor Q := by unfold widthFactor; positivity

theorem layer_exists (p : 0 < m) (q : 0 < Q) (h : m ≤ Q^36) {d : ℝ} (u : d ≤ 1) :
    ∃ k ≤ 36*Q, ∃ j ≤ 2*widthFactor Q, layer m Q k j d := by
  have pos : (0:ℝ) < m := by positivity
  by_cases t : (m:ℝ)*d < 1
  · exact ⟨0,by omega,2*widthFactor Q,le_rfl,by simp only [layer,ite_true];rwa [mul_comm]⟩
  obtain ⟨k,lk,l,r⟩ := levels q h (not_lt.mp t) u
  have le : meshSize m k ≤ d := (div_le_iff₀ pos).mpr (by rwa [mul_comm])
  have lt : d < 2*meshSize m k := by
    rw [meshSize,← mul_div_assoc,lt_div_iff₀ pos,mul_comm d]
    exact r
  obtain ⟨j,c,hj,e⟩ := bin_floor (by unfold meshSize;positivity) le lt (factor_pos q)
  exact ⟨k,lk,j,c.le,by simp [layer,c.ne,le,hj,e]⟩

def boxes (Q : ℕ) := 2*((36*Q+1)*(2*widthFactor Q+1))

theorem boxes_bound (q : 0 < Q) :
    boxes Q ≤ (2*37*(2*(4096*(Nat.factorial 10+1))+1))*Q^17 := by
  let c := 4096*(Nat.factorial 10+1)
  have u : 36*Q+1 ≤ 37*Q := by omega
  have v : 2*widthFactor Q+1 ≤ (2*c+1)*Q^16 := by
    change 2*(c*Q^16)+1 ≤ _
    rw [add_mul,one_mul,mul_assoc 2 c]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ q) _
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul u v)).trans (by
    change _ ≤ 2*37*(2*c+1)*Q^17
    apply le_of_eq; ring)

theorem scale_cover (p : 0 < m) (q : 0 < Q) (h : m ≤ Q^36)
    (x : ℝ → ℝ) (s : Finset ℝ)
    (nearby : ∀ t ∈ s, 0 ≤ near a b (x t) ∧ near a b (x t) ≤ 1)
    (sep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → 1 ≤ |x t-x u| * m)
    (N : ℕ) (pn : 1 ≤ N)
    (localBound : ∀ r : ℝ, 0 < r → ∀ T : Finset ℝ, T ⊆ s →
      (∀ t ∈ T, radius a b (x t) r) →
      (∀ t ∈ T, ∀ u ∈ T, |x t-x u| ≤ r / widthFactor Q) → T.card ≤ N) :
    s.card ≤ N*boxes Q := by
  let d := fun t => near a b (x t)
  let S := (Finset.univ : Finset Bool) ×ˢ ((Finset.range (36*Q+1)) ×ˢ (Finset.range (2*widthFactor Q+1)))
  have lab (t) (ht : t ∈ s) : ∃ l ∈ S, l.1 = side a b (x t) ∧ layer m Q l.2.1 l.2.2 (d t) := by
    obtain ⟨k,u,j,v,e⟩ := layer_exists p q h (nearby t ht).2
    exact ⟨(_,k,j),mem_product.mpr ⟨Finset.mem_univ (side a b (x t)),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le u),mem_range.mpr (Nat.lt_succ_of_le v)⟩⟩,rfl,e⟩
  choose! f mf sf lf using lab
  have cs : S.card = boxes Q := by simp [S,boxes]
  rw [← cs]
  apply card_le_mul_card_image_of_maps_to mf
  rintro ⟨o,k,j⟩ _
  let T := s.filter fun t => f t = (o,k,j)
  have sub : T ⊆ s := filter_subset _ _
  have dd (t) (ht : t ∈ T) : layer m Q k j (d t) := by
    have l := lf t (sub ht)
    rwa [(mem_filter.mp ht).2] at l
  have sides (t) (ht : t ∈ T) : o = side a b (x t) := by
    have l := sf t (sub ht)
    rwa [(mem_filter.mp ht).2] at l
  have dist (t) (ht : t ∈ T) (u) (hu : u ∈ T) :
      |x t-x u| = |d t-d u| := side_dist ((sides _ ht).symm.trans (sides _ hu))
  by_cases jh : j = 2*widthFactor Q
  · apply le_trans _ pn
    apply Finset.card_le_one.mpr
    intro t ht u hu
    by_contra ne
    have bnd := sep t (sub ht) u (sub hu) ne
    rw [dist _ ht _ hu] at bnd
    have z (v) (hv : v ∈ T) : d v*m < 1 := by simpa only [layer,jh,ite_true] using dd v hv
    have w (v) (hv : v ∈ T) : 0 ≤ d v*m := mul_nonneg (nearby _ (sub hv)).1 (by positivity)
    rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← abs_mul,sub_mul] at bnd
    have : |d t*m-d u*m| < 1 := by
      rw [abs_lt]; constructor <;> linarith only [z t ht,z u hu,w t ht,w u hu]
    exact this.not_ge bnd
  have r := fun t ht => dd t ht
  simp only [layer,ite_eq_right jh] at r
  refine localBound (meshSize m k) (by unfold meshSize; positivity) T sub ?_ ?_
  · intro t ht
    obtain ⟨c,e⟩ := le_min_iff.mp (r t ht).1
    constructor <;> linarith
  intro t ht u hu
  rw [dist _ ht _ hu,le_div_iff₀ (Nat.cast_pos.mpr (factor_pos q)),← abs_of_pos
    (Nat.cast_pos.mpr (factor_pos q) : (0:ℝ) < widthFactor Q),← abs_mul,sub_mul,abs_le]
  constructor <;> linarith only [(r t ht).2.1,(r t ht).2.2,(r u hu).2.1,(r u hu).2.2]

end Orchard.ZeroCount
