import Orchard.StripRun
import Orchard.CubicLine
import triples.orchard_grid

/-!
# Completion in a grid of exact triples

The ordinary affine lines joining each row have no common component
with the product of the three column equations. An extra point on a
row, outside the finite configuration, witnesses this directly. The
existing eight-point lemma then completes any missing cell.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

open OrchardPlane (Form Line product escapes onThree)

variable {S : Finset Point} {a b c d e f g h i t x y z : Point}

namespace Regular

def eqn (a b : Point) : Line ℝ :=
  ⟨a.2-b.2,b.1-a.1,a.1*b.2-a.2*b.1⟩

theorem valid (r : Regular S a b c) : (eqn a b).valid := by
  simp only [eqn,Line.valid]
  by_cases hy : a.2-b.2 = 0
  · exact Or.inr fun hx => r.pq (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy))
  · exact Or.inl hy

theorem eqn_val : (eqn a b).val x.1 x.2 = 0 ↔ x ∈ line a b := by
  rw [mem_line,Collinear,eqn,Line.val]
  dsimp
  constructor <;> intro he <;> linear_combination he

theorem extra (r : Regular S a b c) : ∃ x ∈ line a b, x ∉ S := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun he =>
      r.pq (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he).symm)
    obtain ⟨t,ht⟩ := (S.image fun y => (y.2-a.2)/(b.2-a.2)).exists_notMem
    refine ⟨_,along_mem_line a b t,fun hm => ht (mem_image.mpr ⟨_,hm,?_⟩)⟩
    simp [along,mul_div_cancel_left₀ _ hy]
  · obtain ⟨t,ht⟩ := (S.image fun y => (y.1-a.1)/(b.1-a.1)).exists_notMem
    refine ⟨_,along_mem_line a b t,fun hm => ht (mem_image.mpr ⟨_,hm,?_⟩)⟩
    simp [along,mul_div_cancel_left₀ _ hx]

theorem isLine (r : Regular S a b c) : IsLine (line a b) := ⟨a,b,r.pq,rfl⟩

private theorem misses {L M : Set Point} (hL : IsLine L) (hM : IsLine M)
    (hx : x ∈ L) (hn : x ∉ S) (ht : t ∈ S) (htl : t ∈ L) (htm : t ∈ M)
    (hyl : y ∈ L) (hym : y ∉ M) : x ∉ M := by
  intro hxm
  have hne : x ≠ t := fun he => hn (he.symm ▸ ht)
  have he := (line_unique hL hx htl hne).trans (line_unique hM hxm htm hne).symm
  exact hym (he ▸ hyl)

private theorem escape {j k l : Point}
    (r : Regular S a b c) (u : Regular S d e f) (v : Regular S g h i)
    (w : Regular S j k l) (ha : a ∈ line d e) (hb : b ∈ line g h) (hc : c ∈ line j k)
    (h₁ : b ∉ line d e) (h₂ : a ∉ line g h) (h₃ : a ∉ line j k) :
    escapes (eqn a b) (product (eqn d e) (eqn g h) (eqn j k)) := by
  obtain ⟨x,hx,hn⟩ := r.extra
  refine ⟨x.1,x.2,eqn_val.mpr hx,?_⟩
  rw [OrchardPlane.product_val]
  exact mul_ne_zero (mul_ne_zero
    (fun he => misses r.isLine u.isLine hx hn r.p_mem (left_mem_line _ _) ha
      (right_mem_line _ _) h₁ (eqn_val.mp he))
    (fun he => misses r.isLine v.isLine hx hn r.q_mem (right_mem_line _ _) hb
      (left_mem_line _ _) h₂ (eqn_val.mp he)))
    (fun he => misses r.isLine w.isLine hx hn r.r_mem r.col hc
      (left_mem_line _ _) h₃ (eqn_val.mp he))

private theorem on_product (r : Regular S a b c) (s : Regular S d e f) (v : Regular S g h i)
    (hx : x ∈ [a,b,c,d,e,f,g,h,i]) : onThree (eqn a b) (eqn d e) (eqn g h) x := by
  rw [onThree,eqn_val,eqn_val,eqn_val]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (left_mem_line _ _)
  · exact Or.inl (right_mem_line _ _)
  · exact Or.inl r.col
  · exact Or.inr (Or.inl (left_mem_line _ _))
  · exact Or.inr (Or.inl (right_mem_line _ _))
  · exact Or.inr (Or.inl s.col)
  · exact Or.inr (Or.inr (left_mem_line _ _))
  · exact Or.inr (Or.inr (right_mem_line _ _))
  · exact Or.inr (Or.inr v.col)

theorem grid {F : Form ℝ} (r₁ : Regular S a b c) (r₂ : Regular S d e f) (r₃ : Regular S g h i)
    (c₁ : Regular S a d g) (c₂ : Regular S b e h) (c₃ : Regular S c f i)
    (hd : [a,b,c,d,e,f,g,h,i].Nodup) (hx : x ∈ [a,b,c,d,e,f,g,h,i])
    (hz : ∀ t ∈ [a,b,c,d,e,f,g,h,i], t ≠ x → F.value t.1 t.2 = 0) :
    F.value x.1 x.2 = 0 := by
  have col {y : Point} (hy : y ∈ [a,b,c,d,e,f,g,h,i]) :
      onThree (eqn a d) (eqn b e) (eqn c f) y := by
    apply on_product c₁ c₂ c₃
    simp only [List.mem_cons,List.not_mem_nil] at hy ⊢
    grind
  have hn := hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hn
  apply OrchardPlane.grid_eight OrchardPlane.many_ordered r₁.valid r₂.valid r₃.valid
    c₁.valid c₂.valid c₃.valid _ _ _ _ (hd.erase x) _ _ (on_product r₁ r₂ r₃ hx) (col hx)
  · apply escape r₁ c₁ c₂ c₃ (left_mem_line _ _) (left_mem_line _ _) (left_mem_line _ _)
    · rw [c₁.mem_iff r₁.q_mem]
      grind
    · rw [c₂.mem_iff r₁.p_mem]
      grind
    · rw [c₃.mem_iff r₁.p_mem]
      grind
  · apply escape r₂ c₁ c₂ c₃ (right_mem_line _ _) (right_mem_line _ _) (right_mem_line _ _)
    · rw [c₁.mem_iff r₂.q_mem]
      grind
    · rw [c₂.mem_iff r₂.p_mem]
      grind
    · rw [c₃.mem_iff r₂.p_mem]
      grind
  · apply escape r₃ c₁ c₂ c₃ c₁.col c₂.col c₃.col
    · rw [c₁.mem_iff r₃.q_mem]
      grind
    · rw [c₂.mem_iff r₃.p_mem]
      grind
    · rw [c₃.mem_iff r₃.p_mem]
      grind
  · rw [List.length_erase_of_mem hx]
    exact Nat.le_refl 8
  · intro t ht
    obtain ⟨hne,hm⟩ := hd.mem_erase_iff.mp ht
    exact ⟨on_product r₁ r₂ r₃ hm,col hm,hz t hm hne⟩

end Regular
end Orchard.RealRows

#print axioms Orchard.RealRows.Regular.grid
