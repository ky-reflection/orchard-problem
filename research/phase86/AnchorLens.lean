import research.phase86.AnchorRaw

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

theorem hom_diam {a b c d x y H L A : ℝ} (hp : 0 < H) (_lp : 0 ≤ L) (_ap : 0 ≤ A)
    (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0)
    (xl : H ≤ L*|c*x+d|) (yl : H ≤ L*|c*y+d|) (hl : |x-y| ≤ A) :
    |hom a b c d x - hom a b c d y| ≤ L^2*A*(|a*d-b*c|/H^2) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  have eq := congrArg (fun v : ℝ => |v|) (hom_diff a b c d x y hx hy)
  simp only [abs_mul] at eq
  calc
    _ ≤ |hom a b c d x - hom a b c d y| * (L*|c*x+d| * (L*|c*y+d|)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul xl yl hp.le (hp.le.trans xl)) (abs_nonneg _)
    _ = L^2 * (|hom a b c d x - hom a b c d y| * (|c*x+d| * |c*y+d|)) := by ring
    _ = L^2 * (|a*d-b*c| * |x-y|) := by rw [eq]
    _ ≤ L^2 * (|a*d-b*c| * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (abs_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

def span (B : ℕ) := 2*(1+48*B)^2
variable {X Z : Finset ℝ} {B : ℕ}

namespace Raw
variable (p : Raw X Z B)
def w (t : ℤ) := hom p.a p.b p.c p.d t
def H := |p.d| + |p.c| * (p.R+1 : ℝ)
def step := |p.a*p.d-p.b*p.c| / p.H^2
def keep := good p.c p.d p.R B
def retained (U : Finset ℤ) := (U.filter p.keep).image p.w

theorem Hpos : 0 < p.H := by
  unfold H
  rcases eq_or_ne p.c 0 with hc|hc
  · have nd : p.d ≠ 0 := by intro he; exact p.det (by simp [hc,he])
    have := abs_pos.mpr nd
    positivity
  have := abs_pos.mpr hc
  positivity

theorem step_pos : 0 < p.step := by
  exact div_pos (abs_pos.mpr p.det) (sq_pos_of_pos p.Hpos)

theorem strict {t : ℤ} (h : p.keep t) : |p.c| < |p.c*t+p.d| := by
  change |p.c| * (p.R:ℝ) ≤ 16*(B:ℝ)*|p.c*t+p.d| at h
  rcases eq_or_ne p.c 0 with hc|hc
  · have nd : p.d ≠ 0 := by intro he; exact p.det (by simp [hc,he])
    simpa only [hc,abs_zero,zero_mul,zero_add] using abs_pos.mpr nd
  have b : (0:ℝ) < B := by exact_mod_cast p.bpos
  have r : 64*(B:ℝ) ≤ p.R := by exact_mod_cast p.rlow
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 16*(B:ℝ))
  linarith only [h,mul_le_mul_of_nonneg_left r (abs_nonneg p.c),
    mul_pos b (abs_pos.mpr hc)]

theorem nonzero {t : ℤ} (h : p.keep t) : p.c*t+p.d ≠ 0 :=
  abs_pos.mp (lt_of_le_of_lt (abs_nonneg p.c) (p.strict h))

theorem cap {x : ℝ} (h : |x| ≤ p.R+1) : |p.c*x+p.d| ≤ p.H := by
  unfold H
  have e := abs_add_le (p.c*x) p.d
  rw [abs_mul] at e
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg p.c)]

theorem dom_cast {t : ℤ} (ht : t ∈ p.src ∪ p.tgt) : |(t:ℝ)| ≤ p.R := by
  exact_mod_cast (p.dom t ht)

theorem ratio {t : ℤ} (ht : t ∈ p.src ∪ p.tgt) (h : p.keep t) :
    p.H ≤ (1+48*(B:ℝ))*|p.c*t+p.d| := by
  change |p.c| * (p.R:ℝ) ≤ 16*(B:ℝ)*|p.c*t+p.d| at h
  have he : |p.d| ≤ |p.c*t+p.d| + |p.c*t| := by
    simpa using abs_sub (p.c*t+p.d) (p.c*t)
  rw [abs_mul] at he
  have hr : (1:ℝ) ≤ p.R := by
    have : 1 ≤ p.R := by have := p.rlow; have := p.bpos; omega
    exact_mod_cast this
  unfold H
  linarith only [h,he,mul_le_mul_of_nonneg_left (p.dom_cast ht) (abs_nonneg p.c),
    mul_le_mul_of_nonneg_left hr (abs_nonneg p.c)]

theorem width {t u : ℤ} (ht : t ∈ p.src ∪ p.tgt) (hu : u ∈ p.src ∪ p.tgt)
    (kt : p.keep t) (ku : p.keep u) :
    |p.w t - p.w u| ≤ (span B:ℝ)*p.R*p.step := by
  have htu : |(t:ℝ)-u| ≤ 2*p.R := by
    linarith [p.dom_cast ht,p.dom_cast hu,abs_sub (t:ℝ) u]
  have h := hom_diam p.Hpos (by positivity : 0 ≤ 1+48*(B:ℝ))
    (by positivity : 0 ≤ 2*(p.R:ℝ)) (p.nonzero kt) (p.nonzero ku)
    (p.ratio ht kt) (p.ratio hu ku) htu (a := p.a) (b := p.b)
  unfold w span step
  push_cast
  exact h.trans_eq (by ring)

theorem separated {t u : ℤ} (ht : t ∈ p.src ∪ p.tgt) (hu : u ∈ p.src ∪ p.tgt)
    (kt : p.keep t) (ku : p.keep u) (ne : t ≠ u) : p.step ≤ |p.w t - p.w u| := by
  have htu : (1:ℤ) ≤ |t-u| := by have := abs_pos.mpr (sub_ne_zero.mpr ne); omega
  exact step_distance _ _ _ _ _ _ _ (p.nonzero kt) (p.nonzero ku) p.Hpos
    (p.cap (by linarith [p.dom_cast ht])) (p.cap (by linarith [p.dom_cast hu]))
    (by exact_mod_cast htu)

theorem many (U : Finset ℤ) (sub : U ⊆ p.src ∪ p.tgt) (hc : p.R ≤ B*U.card) :
    p.R ≤ 2*B*(p.retained U).card := by
  unfold retained
  rw [card_image_iff.mpr]
  · exact crop_size p.c p.d p.R B p.bpos p.rlow U hc
  intro t ht u hu eq
  obtain ⟨ht',kt⟩ := mem_filter.mp ht
  obtain ⟨hu',ku⟩ := mem_filter.mp hu
  by_contra ne
  have h := p.separated (sub ht') (sub hu') kt ku ne
  rw [eq,sub_self,abs_zero] at h
  exact p.step_pos.not_ge h

theorem source_gap {t : ℤ} (ht : t ∈ p.src) (kt : p.keep t)
    (y : ℝ) (hy : y ∈ X) (ne : p.w t ≠ y) : p.step ≤ |p.w t-y| := by
  have r := p.dom_cast (mem_union_left _ ht)
  have q := p.strict kt
  have pp := sq_lt_sq.mpr q
  have prod : 0 < (p.c*(t+1)+p.d)*(p.c*(t-1)+p.d) := by nlinarith only [pp]
  have n₁ := left_ne_zero_of_mul (ne_of_gt prod)
  have n₂ := right_ne_zero_of_mul (ne_of_gt prod)
  have h0 := p.cap (by linarith : |(t:ℝ)| ≤ p.R+1)
  have l : |(t:ℝ)+1| ≤ p.R+1 := by
    exact abs_le.mpr ⟨by linarith [(abs_le.mp r).1],by linarith [(abs_le.mp r).2]⟩
  have u : |(t:ℝ)-1| ≤ p.R+1 := by
    exact abs_le.mpr ⟨by linarith [(abs_le.mp r).1],by linarith [(abs_le.mp r).2]⟩
  apply neighbor_gap (p.adj t ht).1 (p.adj t ht).2 (opposite _ _ _ _ _ p.det q)
    _ _ y hy ne.symm
  · exact step_distance _ _ _ _ _ _ _ n₁ (p.nonzero kt) p.Hpos (p.cap l) h0 (by simp)
  · exact step_distance _ _ _ _ _ _ _ n₂ (p.nonzero kt) p.Hpos (p.cap u) h0 (by simp)

#print axioms Hpos
#print axioms step_pos
#print axioms strict
#print axioms nonzero
#print axioms cap
#print axioms dom_cast
#print axioms ratio
#print axioms width
#print axioms separated
#print axioms many
#print axioms source_gap

end Raw
#print axioms hom_diam
end
end OrchardAudit86.Anchor
