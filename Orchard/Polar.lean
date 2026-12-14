import Orchard.CubicLine
import Orchard.RealRows
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# The polar conic and the six tangents through an exterior point

Seven common zeros on a cubic and a conic would give an eight-point
pencil after choosing one more real cubic zero and multiplying the
conic by the horizontal and vertical lines through it. The resulting
relation would force a line component. The conic may have degree below
two. No projective completion of the original point set is needed.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form Poly many_ordered)

variable {S : Finset Point} {F G H : Form ℝ} {p q E : Point}

private theorem positive_cubic (a b c M : ℝ) (ha : |a| + |b| + |c| + 1 ≤ M) :
    0 ≤ ((M+a)*M+b)*M+c := by
  have h₁ : 1 ≤ M := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have h₂ : |b| + |c| + 1 ≤ M+a := by linarith [neg_le_abs a]
  have h₃ := le_mul_of_one_le_right
    (show 0 ≤ M+a by linarith [abs_nonneg b, abs_nonneg c]) h₁
  have h₄ : |c| + 1 ≤ (M+a)*M+b := by linarith [neg_le_abs b]
  have h₅ := le_mul_of_one_le_right
    (show 0 ≤ (M+a)*M+b by linarith [abs_nonneg c]) h₁
  linarith [neg_le_abs c]

theorem monic_cubic_root (a b c : ℝ) : ∃ t : ℝ, ((t+a)*t+b)*t+c = 0 := by
  let f := fun t : ℝ => ((t+a)*t+b)*t+c
  let M := |a| + |b| + |c| + 1
  have hb : -M ≤ M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have h : Continuous f := by
    exact (((((continuous_id.add continuous_const).mul continuous_id).add
      continuous_const).mul continuous_id).add continuous_const)
  have hl : f (-M) ≤ 0 := by
    have h₁ := positive_cubic (-a) b (-c) M (by simp [M])
    dsimp [f]
    linarith
  have hr : 0 ≤ f M := positive_cubic a b c M le_rfl
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hb h.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) from ⟨hl,hr⟩)
  exact ⟨t,ht⟩

/-- Each full real cubic has a zero outside any prescribed finite set.
    A shear puts a genuine monic cubic on every vertical fibre. -/
theorem extra_zero (hf : F.full) (S : Finset Point) :
    ∃ p ∉ S, F.value p.1 p.2 = 0 := by
  obtain ⟨t,ht⟩ := OrchardPlane.top_nonzero many_ordered hf
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨x,hx⟩ := (S.image fun p => p.1 - t*p.2).exists_notMem
  let P := F.shear t
  obtain ⟨y,hy⟩ := monic_cubic_root (P.a x) (P.b x) (P.c x)
  have hz : (F.shear t).value x y = 0 := by
    simpa only [OrchardPlane.Cubic.value, OrchardPlane.eval3, mul_one, P] using hy
  refine ⟨(x+t*y,y),?_,?_⟩
  · intro h
    exact hx (Finset.mem_image.mpr ⟨_,h,by simp⟩)
  · dsimp only
    rw [← OrchardPlane.shear_eq ht, hz, mul_zero]

private def addForm (F G : Form ℝ) : Form ℝ :=
  ⟨F.c30+G.c30,F.c21+G.c21,F.c12+G.c12,F.c03+G.c03,
   F.c20+G.c20,F.c11+G.c11,F.c02+G.c02,F.c10+G.c10,F.c01+G.c01,F.c00+G.c00⟩

private theorem add_value (F G : Form ℝ) (x y : ℝ) :
    (addForm F G).value x y = F.value x y + G.value x y := by
  dsimp only [Form.value, addForm]
  ring1

/-- A nonzero second form of lower degree can also be used in the
    eight-point pencil. Add the first cubic before applying the lemma. -/
theorem pencil_of_nonzero (hf : F.full) (hl : F.noLine)
    (hg : ∃ x y, G.value x y ≠ 0) (hne : OrchardPlane.differentForms F G)
    (h8 : 8 ≤ S.card) (h : ∀ p ∈ S, F.value p.1 p.2 = 0 ∧
      G.value p.1 p.2 = 0 ∧ H.value p.1 p.2 = 0) : OrchardPlane.inPencil F G H := by
  by_cases hfull : G.full
  · exact OrchardPlane.affine_pencil many_ordered hf hl hfull hne S.toList
      S.nodup_toList (by rwa [Finset.length_toList]) (fun p hp => h p (Finset.mem_toList.mp hp))
  have he : (addForm F G).full := by
    have h₁ : G.c30 = 0 := by_contra fun hn => hfull (Or.inl hn)
    have h₂ : G.c21 = 0 := by_contra fun hn => hfull (Or.inr (Or.inl hn))
    have h₃ : G.c12 = 0 := by_contra fun hn => hfull (Or.inr (Or.inr (Or.inl hn)))
    have h₄ : G.c03 = 0 := by_contra fun hn => hfull (Or.inr (Or.inr (Or.inr hn)))
    simpa only [Form.full, addForm, h₁, h₂, h₃, h₄, add_zero] using hf
  have hd : OrchardPlane.differentForms F (addForm F G) := by
    intro a b _ hb
    by_cases hab : a = b
    · obtain ⟨x,y,hxy⟩ := hg
      refine ⟨x,y,?_⟩
      rw [add_value,hab]
      intro h'
      exact hxy (add_left_cancel (((mul_left_cancel₀ hb h').symm).trans (add_zero _).symm))
    · obtain ⟨x,y,hxy⟩ := hne (a-b) b (sub_ne_zero.mpr hab) hb
      refine ⟨x,y,?_⟩
      rw [add_value]
      intro h'
      apply hxy
      linear_combination h'
  obtain ⟨a,b,heq⟩ := OrchardPlane.affine_pencil (H := H) many_ordered hf hl he hd
    S.toList S.nodup_toList (by rwa [Finset.length_toList]) (by
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := h p (Finset.mem_toList.mp hp)
      exact ⟨h₁,by rw [add_value,h₁,h₂,add_zero],h₃⟩)
  refine ⟨a+b,b,?_⟩
  intro x y
  rw [heq, add_value]
  ring1

/-- An affine quadratic polynomial, including all degree drops. -/
structure Quad where
  c20 : ℝ
  c11 : ℝ
  c02 : ℝ
  c10 : ℝ
  c01 : ℝ
  c00 : ℝ

namespace Quad

def value (Q : Quad) (x y : ℝ) :=
  (Q.c20*x+Q.c11*y+Q.c10)*x + (Q.c02*y+Q.c01)*y + Q.c00

theorem horizontal (Q : Quad) (y : ℝ) : Poly (fun x => Q.value x y) := by
  rw [show (fun x => Q.value x y) = (fun x =>
    (Q.c20*x + (Q.c11*y+Q.c10))*x + ((Q.c02*y+Q.c01)*y+Q.c00)) by
      funext x; unfold value; ring1]
  exact (OrchardPlane.quadratic_poly _ _ _).poly

theorem vertical (Q : Quad) (x : ℝ) : Poly (fun y => Q.value x y) := by
  rw [show (fun y => Q.value x y) = (fun y =>
    (Q.c02*y + (Q.c11*x+Q.c01))*y + ((Q.c20*x+Q.c10)*x+Q.c00)) by
      funext y; unfold value; ring1]
  exact (OrchardPlane.quadratic_poly _ _ _).poly

def mulX (Q : Quad) (a : ℝ) : Form ℝ :=
  ⟨Q.c20,Q.c11,Q.c02,0,Q.c10-a*Q.c20,Q.c01-a*Q.c11,-a*Q.c02,
   Q.c00-a*Q.c10,-a*Q.c01,-a*Q.c00⟩

def mulY (Q : Quad) (b : ℝ) : Form ℝ :=
  ⟨0,Q.c20,Q.c11,Q.c02,-b*Q.c20,Q.c10-b*Q.c11,Q.c01-b*Q.c02,
   -b*Q.c10,Q.c00-b*Q.c01,-b*Q.c00⟩

theorem mulX_value (Q : Quad) (a x y : ℝ) :
    (Q.mulX a).value x y = (x-a)*Q.value x y := by
  dsimp only [mulX, Form.value, value]
  ring1

theorem mulY_value (Q : Quad) (b x y : ℝ) :
    (Q.mulY b).value x y = (y-b)*Q.value x y := by
  dsimp only [mulY, Form.value, value]
  ring1

variable {Q : Quad}

theorem mulX_nonzero (hQ : ∃ x y, Q.value x y ≠ 0) (a : ℝ) :
    ∃ x y, (Q.mulX a).value x y ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := hQ
  by_contra hn
  apply hxy
  apply OrchardPlane.unique_off many_ordered (Q.horizontal y) a _ x
  intro t ht
  by_contra h
  exact hn ⟨t,y,by rw [mulX_value]; exact mul_ne_zero (sub_ne_zero.mpr ht) h⟩

theorem no_pencil (hQ : ∃ x y, Q.value x y ≠ 0) (hl : F.noLine) (p : Point) :
    ¬ OrchardPlane.inPencil F (Q.mulX p.1) (Q.mulY p.2) := by
  rintro ⟨a,b,he⟩
  have hv (x y : ℝ) :
      (y-p.2-b*(x-p.1))*Q.value x y = a*F.value x y := by
    have h := he x y
    rw [mulX_value, mulY_value] at h
    linear_combination h
  obtain ⟨t,ht⟩ := hl p.1 p.2 1 b (Or.inl one_ne_zero)
  have ha : a = 0 := by
    have hm := hv (p.1+1*t) (p.2+b*t)
    rw [show p.2+b*t-p.2-b*(p.1+1*t-p.1) = 0 by ring1,zero_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right ht
  obtain ⟨x,y,hxy⟩ := hQ
  apply hxy
  apply OrchardPlane.unique_off many_ordered (Q.vertical x) (p.2+b*(x-p.1)) _ y
  intro s hs
  have hm := hv x s
  rw [ha,zero_mul,sub_sub] at hm
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hs)

theorem six (hf : F.full) (hl : F.noLine) (hQ : ∃ x y, Q.value x y ≠ 0)
    (h : ∀ p ∈ S, F.value p.1 p.2 = 0 ∧ Q.value p.1 p.2 = 0) : S.card ≤ 6 := by
  by_contra hn
  obtain ⟨r,hr,hz⟩ := extra_zero hf S
  have hd : OrchardPlane.differentForms F (Q.mulX r.1) := by
    intro a b ha _
    obtain ⟨t,ht⟩ := hl r.1 r.2 0 1 (Or.inr one_ne_zero)
    refine ⟨r.1+0*t,r.2+1*t,?_⟩
    rw [mulX_value,zero_mul,add_zero,sub_self,zero_mul,mul_zero]
    simpa only [zero_mul,add_zero] using mul_ne_zero ha ht
  apply no_pencil hQ hl r
  apply pencil_of_nonzero (S := insert r S) hf hl (mulX_nonzero hQ r.1) hd
  · rw [Finset.card_insert_of_notMem hr]
    omega
  · intro p hp
    rw [mulX_value,mulY_value]
    rcases Finset.mem_insert.mp hp with rfl | hm
    · simp [hz]
    · obtain ⟨h₁,h₂⟩ := h p hm
      simp [h₁,h₂]

end Quad
/-- The affine equation of the homogeneous first polar at E. -/
def polar (F : Form ℝ) (E : Point) : Quad :=
  ⟨F.c20 + 3*E.1*F.c30 + E.2*F.c21,
   F.c11 + 2*E.1*F.c21 + 2*E.2*F.c12,
   F.c02 + E.1*F.c12 + 3*E.2*F.c03,
   2*F.c10 + 2*E.1*F.c20 + E.2*F.c11,
   2*F.c01 + E.1*F.c11 + 2*E.2*F.c02,
   3*F.c00 + E.1*F.c10 + E.2*F.c01⟩

theorem polar_value (F : Form ℝ) (E p : Point) :
    (polar F E).value p.1 p.2 = direction F p E + 3*F.value p.1 p.2 := by
  dsimp only [Quad.value, polar, direction, Form.value, Form.dx, Form.dy]
  ring1

theorem polar_nonzero (he : F.value E.1 E.2 ≠ 0) :
    ∃ x y, (polar F E).value x y ≠ 0 := by
  refine ⟨E.1,E.2,?_⟩
  rw [polar_value]
  simpa only [direction, sub_self, zero_mul, zero_add] using
    mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) he

theorem tangent_card_off (S : Finset Point) (hf : F.full) (hl : F.noLine)
    (he : F.value E.1 E.2 ≠ 0) :
    ((smoothSet S F).filter fun p => E ∈ tangent F p).card ≤ 6 := by
  apply Quad.six hf hl (polar_nonzero he)
  intro p hp
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
  have hz := (mem_smoothSet.mp hm).2.1
  exact ⟨hz,by rw [polar_value,mem_tangent.mp ht,hz,mul_zero,zero_add]⟩

theorem no_singular_tangent (hl : F.noLine) (he : F.value E.1 E.2 = 0)
    (hs : ¬ F.smooth E) (hp : F.value p.1 p.2 = 0) (hps : F.smooth p) :
    E ∉ tangent F p := by
  intro ht
  have hne : p ≠ E := fun h => hs (h ▸ hps)
  exact hs (tangent_pair hl hne hp he (mem_tangent.mp ht)).2.2

theorem no_singular_chord (hl : F.noLine) (he : F.value E.1 E.2 = 0)
    (hs : ¬ F.smooth E) (hp : F.value p.1 p.2 = 0) (hps : F.smooth p)
    (hq : F.value q.1 q.2 = 0) (hqs : F.smooth q) (hpq : p ≠ q) : E ∉ line p q := by
  intro ht
  have hep : E ≠ p := fun h => hs (h.symm ▸ hps)
  have heq : E ≠ q := fun h => hs (h.symm ▸ hqs)
  have hline := line_unique (show IsLine (line p q) from ⟨p,q,hpq,rfl⟩)
    ht (left_mem_line _ _) hep
  have hm : q ∈ line E p := hline ▸ right_mem_line p q
  exact third_transverse hl hep he hp hq hm heq.symm hpq.symm (direction_zero hs p)

/-- An original outside the smooth set is either strictly off the
    cubic or singular on it. The latter contributes no tangents. -/
theorem tangent_card_le_six (S : Finset Point) (hf : F.full) (hl : F.noLine)
    (he : E ∉ smoothSet S F) (hE : E ∈ S) :
    ((smoothSet S F).filter fun p => E ∈ tangent F p).card ≤ 6 := by
  by_cases hz : F.value E.1 E.2 = 0
  · have hs : ¬ F.smooth E := fun h => he (mem_smoothSet.mpr ⟨hE,hz,h⟩)
    have hn : ((smoothSet S F).filter fun p => E ∈ tangent F p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
      obtain ⟨_,hz',hs'⟩ := mem_smoothSet.mp hm
      exact no_singular_tangent hl hz hs hz' hs' ht
    rw [hn]
    decide
  · exact tangent_card_off S hf hl hz

end Orchard.RealRows

#print axioms Orchard.RealRows.extra_zero
#print axioms Orchard.RealRows.pencil_of_nonzero
#print axioms Orchard.RealRows.Quad.six
#print axioms Orchard.RealRows.polar_value
#print axioms Orchard.RealRows.no_singular_tangent
#print axioms Orchard.RealRows.no_singular_chord
#print axioms Orchard.RealRows.tangent_card_le_six
