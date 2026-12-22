import triples.orchard_all
import triples.orchard_uniform
import triples.orchard_weights

/- Arithmetic between the geometric five-column cover and the infinite
   tail. All charges below come from one system at price eight. The
   construction, classification and local payments are still geometric
   obligations. -/
namespace OrchardTail
open OrchardLosses (Small covers_small total total_le total_const total_perm total_add)
open OrchardIncidence (sum_nn sum_scale sum_sub)
open OrchardRange (TailInput tail_exclusion)
set_option maxHeartbeats 4000000

/-- Here k counts points off a cubic, while k + e also includes the
    singular originals. Only the smooth complement uses Small. -/
theorem complement {n k e : Int} (hn : 559 ≤ n) (he : e ≤ 1)
    (hk : 1 ≤ k+e) (hs : ¬ Small (n-k-e) (k+e)) : 102 ≤ k := by
  apply Classical.byContradiction
  intro h
  apply hs
  rw [show n-k-e = n-(k+e) by omega]
  exact covers_small n (k+e) (Or.inr ⟨hn,by omega⟩) hk

/-- The older strict comparison in OrchardRange.large_cubic need not
    follow from failure of Small, even with no singular original. -/
theorem distinct_tests :
    ¬ Small (1400-262) 262 ∧ 31*(262+1 : Int) ≤ 6*(1400-32) := by
  unfold Small
  decide +kernel

/-- The original price-nine calculation needs only k ≥ 102. -/
theorem large_cubic_nine {n k : Int} (hn : 559 ≤ n) (hk : 102 ≤ k)
    (hp : 130 ≤ n-k → 2*((n-k)*(k+18)) ≤ 193*n-1402) : n-k ≤ 129 := by
  apply Classical.byContradiction
  intro ha
  have h₁ := hp (by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-102 by omega) (show 0 ≤ n-k-120 by omega)
  have eq : (n-k)*(k+18) = 120*(n-102)+(k-102)*(n-k-120) := by grind
  omega

/-- At large sizes the price-eight bound already suffices, charging
    just eight per interior pivot and 8a/9 per exterior pivot. -/
theorem large_cubic_eight {n k : Int} (hn : 809 ≤ n) (hk : 102 ≤ k)
    (hp : 130 ≤ n-k → 8*((n-k)*(k+9)) ≤ 9*(87*n-630)) : n-k ≤ 129 := by
  apply Classical.byContradiction
  intro ha
  have h₁ := hp (by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-102 by omega) (show 0 ≤ n-k-111 by omega)
  have eq : (n-k)*(k+9) = 111*(n-102)+(k-102)*(n-k-111) := by grind
  omega

/-- Each entry is the number of partners of one retained strip.
    Partners on several strips may be counted more than once. -/
structure Pivot where
  sizes : List Nat
  omitted : Nat

namespace Pivot
def count (p : Pivot) : Int := p.sizes.length
def holes (p : Pivot) : Int := p.omitted
def charge (p : Pivot) := 8*p.count + p.holes
def span (p : Pivot) := total p.sizes (fun x => (x : Int))
def Covers (p : Pivot) (n : Int) := n-1 ≤ p.span + p.holes

variable {p : Pivot} {n : Int}

theorem holes_nn (p : Pivot) : 0 ≤ p.holes := by unfold holes; omega
theorem count_nn (p : Pivot) : 0 ≤ p.count := by unfold count; omega

theorem span_le {m : Int} (h : ∀ s ∈ p.sizes, (s : Int) ≤ m) :
    p.span ≤ p.count*m := by
  have hs := total_le p.sizes (g:=fun _ => m) h
  rw [total_const] at hs
  exact hs

theorem eight (h : p.Covers n) (hn : 9 ≤ n) : 8 ≤ p.charge := by
  have hu := holes_nn p
  unfold Covers span at h
  unfold charge count
  cases he : p.sizes with
  | nil => simp [he,total] at h; simp; omega
  | cons x xs => simp; omega

theorem sixteen (h : p.Covers n) (hn : 17 ≤ n)
    (hs : ∀ s ∈ p.sizes, (s : Int) ≤ n-9) : 16 ≤ p.charge := by
  have hw := span_le hs
  have hu := holes_nn p
  have hb := count_nn p
  unfold Covers at h
  unfold charge
  by_cases h₀ : p.count = 0
  · rw [h₀,Int.zero_mul] at hw; omega
  by_cases h₁ : p.count = 1
  · rw [h₁,Int.one_mul] at hw; omega
  omega

end Pivot

/-- A partition by position relative to one integral cubic.
    Exterior strips each meet it at most nine times. -/
def Cubic (P : List Pivot) (n a : Int) : Prop :=
  130 ≤ a →
    ∃ (e : Int) (I O : List Pivot), 0 ≤ e ∧ e ≤ 1 ∧ 1 ≤ n-a+e ∧
      ¬ Small (a-e) (n-a+e) ∧ P.Perm (I ++ O) ∧ (I.length : Int) = a ∧
      ∀ p ∈ O, a ≤ 9*p.count + p.holes

/-- For a conic take the interior, clean exterior and remaining pivots.
    The rough bound comes from secants. The sharp payments are only
    needed for populations of at least 92. -/
def Conic (P : List Pivot) (n a y X : Int) : Prop :=
  2*a ≤ n+8 ∧ (92 ≤ a →
    ∃ I O R : List Pivot, P.Perm (I ++ O ++ R) ∧ (I.length : Int) = a ∧
      2*n-8*y-X-2*a ≤ 2*(O.length : Int) ∧
      (∀ p ∈ I, 2*a-2-X ≤ 2*p.charge) ∧ (∀ p ∈ O, a ≤ p.charge))

/-- L is the maximum line size, y the number of four-point lines and
    X the unordered pair cost of lines of size at least five. -/
structure Cover (P : List Pivot) (n L y X : Int) : Prop where
  size : (P.length : Int) = n
  line : 0 ≤ L ∧ L*(L-1) ≤ 2*(n-4)
  high : 0 ≤ y ∧ 0 ≤ X
  budget : total P Pivot.charge ≤ 87*n-630-384*y-76*X
  covers : ∀ p ∈ P, p.Covers n
  strips : ∀ p ∈ P, ∀ s ∈ p.sizes,
    (s : Int) ≤ 2*L ∨ (∃ a : Int, (s : Int) < a ∧ Cubic P n a) ∨
    (∃ a : Int, (s : Int) ≤ a ∧ Conic P n a y X)

namespace Cover
variable {P : List Pivot} {n L y X : Int}

private theorem add_tally (I O : List Pivot) (f : Pivot → Int) :
    total (I ++ O) f = total I f + total O f := by
  simp [total]

theorem cubic_cap (c : Cover P n L y X) (hn : 809 ≤ n)
    {a : Int} (h : Cubic P n a) : a ≤ 129 := by
  by_cases ha : 130 ≤ a
  · obtain ⟨e,I,O,_,he,hk,hs,hp,hi,ho⟩ := h ha
    have hK := complement (n:=n) (k:=n-a) (by omega) he hk (by
      rw [show n-(n-a)-e = a-e by omega]
      exact hs)
    have h₁ := total_le I (f:=fun _ => 8) (g:=Pivot.charge) (by
      intro p hpi
      have hm := hp.mem_iff.mpr (List.mem_append.mpr (Or.inl hpi))
      exact Pivot.eight (c.covers p hm) (by omega))
    have h₂ := total_le O (f:=fun _ => 8*a) (g:=fun p => 9*p.charge) (by
      intro p hpo
      have := ho p hpo
      have := p.holes_nn
      unfold Pivot.charge
      omega)
    have heq : (O.length : Int) = n-a := by
      have := hp.length_eq
      rw [List.length_append] at this
      have := c.size
      omega
    rw [total_const,hi] at h₁
    rw [total_const,heq,sum_scale] at h₂
    have hb := c.budget
    rw [total_perm hp,add_tally] at hb
    have := c.high
    have hd : 8*(a*(n-a+9)) = (n-a)*(8*a)+9*(a*8) := by grind
    have hl := large_cubic_eight (k:=n-a) hn hK (by
      rw [show n-(n-a) = a by omega]
      omega)
    omega
  omega

/-- A single retained strip must leave at least eight partners uncovered.
    This uses only the rough line and conic bounds and the cubic cap. -/
theorem rough (c : Cover P n L y X) (hn : 809 ≤ n)
    {p : Pivot} (hp : p ∈ P) {s : Nat} (hs : s ∈ p.sizes) : (s : Int) ≤ n-9 := by
  rcases c.strips p hp s hs with h | ⟨a,ha,h⟩ | ⟨a,ha,h⟩
  · obtain ⟨hl,hb⟩ := c.line
    by_cases h' : L < 7
    · omega
    have := Int.mul_le_mul_of_nonneg_left (show 6 ≤ L-1 by omega) hl
    omega
  · have := c.cubic_cap hn h
    omega
  · have := h.1
    omega

theorem minimum (c : Cover P n L y X) (hn : 809 ≤ n)
    (p : Pivot) (hp : p ∈ P) : 16 ≤ p.charge :=
  Pivot.sixteen (c.covers p hp) (by omega) (fun _ hs => c.rough hn hp hs)

/-- Charging the first 76 units of excess suffices for the tail.
    No separate bound on 7y + X or division into slopes is required. -/
theorem conic_cap (c : Cover P n L y X) (hn : 809 ≤ n)
    {a : Int} (h : Conic P n a y X) : a ≤ 91 := by
  apply Classical.byContradiction
  intro ha
  obtain ⟨I,O,R,hp,hi,ho,inside,outside⟩ := h.2 (by omega)
  let f := fun p : Pivot => 2*p.charge-32
  have nn (p : Pivot) (hm : p ∈ I ++ O ++ R) : 0 ≤ f p := by
    have := c.minimum hn p (hp.mem_iff.mpr hm)
    unfold f
    omega
  have hI : 76*(2*a-34-X) ≤ total I f := by
    by_cases hx : 0 ≤ 2*a-34-X
    · have he := total_le I (f:=fun _ => 2*a-34-X) (g:=f) (by
        intro p hm
        have := inside p hm
        unfold f
        omega)
      rw [total_const,hi] at he
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) hx) he
    have := sum_nn I (f:=f) (fun p hm => nn p (by simp [hm]))
    omega
  have hO : (O.length : Int)*152 ≤ total O f := by
    rw [← total_const]
    apply total_le
    intro p hm
    have := outside p hm
    unfold f
    omega
  have hR := sum_nn R (f:=f) (fun p hm => nn p (by simp [hm]))
  have eq : total P f = total I f + total O f + total R f := by
    rw [total_perm hp,add_tally,add_tally]
  have scale : total P f = 2*total P Pivot.charge - (P.length : Int)*32 := by
    unfold f
    rw [sum_sub,sum_scale,total_const]
  have := c.budget
  have := c.high
  have := c.size
  omega

theorem strip_cap (c : Cover P n L y X) (hn : 809 ≤ n)
    {p : Pivot} (hp : p ∈ P) {s : Nat} (hs : s ∈ p.sizes) :
    (s : Int) ≤ max 128 (2*L) := by
  rcases c.strips p hp s hs with h | ⟨a,ha,h⟩ | ⟨a,ha,h⟩
  · omega
  · have := c.cubic_cap hn h
    omega
  · have := c.conic_cap hn h
    omega

theorem tail (c : Cover P n L y X) (hn : 809 ≤ n) : TailInput n := by
  refine ⟨L,total P Pivot.count,total P Pivot.holes,c.line.1,
    sum_nn P (fun p _ => p.holes_nn),c.line.2,?_,?_⟩
  · have hb := c.budget
    unfold Pivot.charge at hb
    rw [total_add,sum_scale] at hb
    have := c.high
    omega
  let M := max 128 (2*L)
  have h := total_le P (f:=fun _ => n-1) (g:=fun p => M*p.count+p.holes) (by
    intro p hp
    have hs := Pivot.span_le (m:=M) (fun s hs => c.strip_cap hn hp hs)
    have hc := c.covers p hp
    rw [Int.mul_comm] at hs
    unfold Pivot.Covers at hc
    omega)
  rw [total_const,c.size,total_add,sum_scale] at h
  exact h

theorem exclude (c : Cover P n L y X) (hn : 1400 ≤ n) : False :=
  tail_exclusion n hn (c.tail (by omega))

end Cover
end OrchardTail

#print axioms OrchardTail.complement
#print axioms OrchardTail.distinct_tests
#print axioms OrchardTail.large_cubic_nine
#print axioms OrchardTail.large_cubic_eight
#print axioms OrchardTail.Cover.cubic_cap

#print axioms OrchardTail.Cover.rough
#print axioms OrchardTail.Cover.minimum
#print axioms OrchardTail.Cover.conic_cap
#print axioms OrchardTail.Cover.strip_cap
#print axioms OrchardTail.Cover.tail
#print axioms OrchardTail.Cover.exclude
