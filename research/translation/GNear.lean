import research.translation.GBins
import research.translation.GTransform

/-! Near lines are charged once across the whole grid. A small
determinant and a short integral direction specify a parallel line. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

def Box (K : ℕ) (x : Point) :=
  ∃ i j : ℕ, i < K ∧ j < K ∧ x.1 = i ∧ x.2 = j

theorem Box.swap {K : ℕ} {x : Point} (hx : Box K x) : Box K x.swap := by
  obtain ⟨i,j,hi,hj,hx,hy⟩ := hx
  exact ⟨j,i,hj,hi,hy,hx⟩

def area (p x : Point) (a b : ℝ) := (x.1-p.1)*b - (x.2-p.2)*a
def Near (L M : ℕ) (p x : Point) :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ L ∧ |b| ≤ L ∧ |area p x a b| ≤ M

variable {K L M : ℕ} {p x y : Point}

theorem distances (hp : Box K p) (hx : Box K x) :
    |x.1-p.1| ≤ (K:ℝ) ∧ |x.2-p.2| ≤ (K:ℝ) := by
  obtain ⟨i,j,hi,hj,e,f⟩ := hp
  obtain ⟨s,t,hs,ht,g,h⟩ := hx
  have a : (i:ℝ) < K := by exact_mod_cast hi
  have b : (j:ℝ) < K := by exact_mod_cast hj
  have c : (s:ℝ) < K := by exact_mod_cast hs
  have d : (t:ℝ) < K := by exact_mod_cast ht
  rw [e,f,g,h,abs_le,abs_le]
  have := Nat.cast_nonneg (α := ℝ) i
  have := Nat.cast_nonneg (α := ℝ) j
  have := Nat.cast_nonneg (α := ℝ) s
  have := Nat.cast_nonneg (α := ℝ) t
  constructor <;> constructor <;> linarith

private theorem integral (hp : Box K p) (hx : Box K x) :
    ∃ a b : ℤ, (a:ℝ) = x.1-p.1 ∧ (b:ℝ) = x.2-p.2 := by
  obtain ⟨i,j,_,_,e,f⟩ := hp
  obtain ⟨s,t,_,_,g,h⟩ := hx
  exact ⟨(s:ℤ)-i,(t:ℤ)-j,by simp [g,e],by simp [h,f]⟩

theorem near_of_pair {u v : Point} (hu : Box K u) (hv : Box K v) (ne : u ≠ v)
    (h1 : |v.1-u.1| ≤ (L:ℝ)) (h2 : |v.2-u.2| ≤ (L:ℝ))
    (h3 : |area p x (v.1-u.1) (v.2-u.2)| ≤ (M:ℝ)) : Near L M p x := by
  obtain ⟨a,b,ha,hb⟩ := integral hu hv
  rw [← ha] at h1 h3
  rw [← hb] at h2 h3
  refine ⟨a,b,?_,by exact_mod_cast h1,by exact_mod_cast h2,h3⟩
  by_contra! h
  rw [h.1,Int.cast_zero] at ha
  rw [h.2,Int.cast_zero] at hb
  exact ne (Prod.ext (by linarith) (by linarith))

theorem box_line (U : Finset Point) (hx : ∀ x ∈ U, Box K x)
    (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) (d : ℤ)
    (he : ∀ x ∈ U, area p x a b = (d:ℝ)) : U.card ≤ K := by
  have helper (f : Point → ℝ) (h : ∀ x ∈ U, ∃ i < K, f x = i)
      (hi : Set.InjOn f ↑U) : U.card ≤ K := by
    have hsub : Set.MapsTo f ↑U ↑((range K).image fun i : ℕ => (i:ℝ)) := by
      intro x h1
      obtain ⟨i,hi,e⟩ := h x h1
      exact mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩
    exact (card_le_card_of_injOn _ hsub hi).trans (card_image_le.trans (card_range K).le)
  rcases hn with h|h
  · apply helper Prod.fst
    · intro x h
      obtain ⟨i,_,hi,_,e,_⟩ := hx x h
      exact ⟨i,hi,e⟩
    intro x h1 y h2 e
    have ex := he _ h1
    have ey := he _ h2
    unfold area at ex ey
    rw [e] at ex
    exact Prod.ext e (mul_right_cancel₀ (show (a:ℝ) ≠ 0 by exact_mod_cast h) (by linarith))
  · apply helper Prod.snd
    · intro x h
      obtain ⟨_,j,_,hj,_,e⟩ := hx x h
      exact ⟨j,hj,e⟩
    intro x h1 y h2 e
    have ex := he _ h1
    have ey := he _ h2
    unfold area at ex ey
    rw [e] at ex
    exact Prod.ext (mul_right_cancel₀ (show (b:ℝ) ≠ 0 by exact_mod_cast h) (by linarith)) e

def shifts (L : ℕ) := Icc (-(L:ℤ)) L

theorem near_count (hp : Box K p) (U : Finset Point) (hx : ∀ x ∈ U, Box K x) (L M : ℕ) :
    (U.filter (Near L M p)).card ≤ ((2*L+1)*((2*L+1)*(2*M+1)))*K := by
  let I := shifts L ×ˢ (shifts L ×ˢ shifts M)
  let W := fun t : ℤ × ℤ × ℤ => U.filter fun x =>
    (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧ area p x t.1 t.2.1 = (t.2.2:ℝ)
  have sub : U.filter (Near L M p) ⊆ I.biUnion W := by
    intro x h
    obtain ⟨h,a,b,nz,ha,hb,hd⟩ := mem_filter.mp h
    obtain ⟨i,j,e,f⟩ := integral hp (hx _ h)
    let d := i*b-j*a
    have he : area p x a b = (d:ℝ) := by simp [area,d,e,f]
    rw [he] at hd
    have dh : |d| ≤ (M:ℤ) := by exact_mod_cast hd
    have hi : (a,b,d) ∈ I := mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha),
      mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hb),mem_Icc.mpr (abs_le.mp dh)⟩⟩
    exact mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨h,nz,he⟩⟩
  have cap (t) (_ : t ∈ I) : (W t).card ≤ K := by
    by_cases h : (W t).Nonempty
    · obtain ⟨x,hx'⟩ := h
      exact box_line (p := p) _ (fun y hy => hx y (mem_filter.mp hy).1)
        _ _ (mem_filter.mp hx').2.1 t.2.2 (fun y hy => (mem_filter.mp hy).2.2)
    simp [not_nonempty_iff_eq_empty.mp h]
  have bound : (I.biUnion W).card ≤ I.card * K :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ cap)
  have size (t) : (shifts t).card = 2*t+1 := by rw [shifts,Int.card_Icc]; omega
  simp only [I,card_product,size] at bound
  exact (card_le_card sub).trans bound

/-- In a fixed slope bin the absolute determinant is at most M. -/
theorem bin_area {B : ℕ} (hb : 0 < B) (scale : K*K ≤ B*M)
    (hp : Box K p) (hx : Box K x) (hy : Box K y) (nx : x.1-p.1 ≠ 0) (ny : y.1-p.1 ≠ 0)
    (sx : |(x.2-p.2)/(x.1-p.1)| ≤ 1) (sy : |(y.2-p.2)/(y.1-p.1)| ≤ 1)
    (e : bin B ((x.2-p.2)/(x.1-p.1)) = bin B ((y.2-p.2)/(y.1-p.1))) :
    |area p x (y.1-x.1) (y.2-x.2)| ≤ (M:ℝ) := by
  have eq : area p x (y.1-x.1) (y.2-x.2) =
      (x.1-p.1)*(y.1-p.1)*((y.2-p.2)/(y.1-p.1) - (x.2-p.2)/(x.1-p.1)) := by
    unfold area
    field_simp
    ring
  have h := bin_close sx sy e
  have lim : (K:ℝ)*K ≤ (B:ℝ)*M := by exact_mod_cast scale
  have b : (0:ℝ) < B := by exact_mod_cast hb
  rw [eq,abs_mul,abs_mul]
  apply le_of_mul_le_mul_left _ b
  rw [mul_left_comm]
  exact (mul_le_mul (mul_le_mul (distances hp hx).1 (distances hp hy).1
    (abs_nonneg _) (Nat.cast_nonneg _)) h (mul_nonneg b.le (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans (by simpa using lim)

#print axioms near_count
#print axioms bin_area

end FrameGrid
end Orchard.RealRows.TheoremC
