import Orchard.StripRows

/-!
# Closing an incomplete grid on a cubic

Three exact triple lines carry nine points of a cubic. Two transversal
lines already cover six of them. A third exact triple line through
two of the remaining points must pass through the last point, provided
the cubic contains at least ten originals. The extra original rules out
the product of the first three lines as the cubic.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Regular
open OrchardPlane (Line Form product escapes onThree)

variable {S : Finset Point} {a b c d e f g h i z : Point} {F : Form ℝ}

private theorem escape_pair {U V W : Line ℝ}
    (hu : U.val a.1 a.2 = 0) (hv : V.val b.1 b.2 = 0)
    (hu' : U.val b.1 b.2 ≠ 0) (hv' : V.val a.1 a.2 ≠ 0)
    (hw : W.val a.1 a.2 ≠ 0 ∨ W.val b.1 b.2 ≠ 0) :
    escapes (eqn a b) (product U V W) := by
  have he (L : Line ℝ) (t : ℝ) :
      L.val (along a b t).1 (along a b t).2 =
        (1-t) * L.val a.1 a.2 + t * L.val b.1 b.2 := by
    simp only [Line.val,along]
    ring1
  obtain ⟨t,ht,hw'⟩ : ∃ t : ℝ, 2 ≤ t ∧ W.val (along a b t).1 (along a b t).2 ≠ 0 := by
    by_cases hn : W.val (along a b 2).1 (along a b 2).2 = 0
    · refine ⟨3,by norm_num,?_⟩
      intro hn'
      rw [he] at hn hn'
      rcases hw with h|h <;> apply h <;> linarith only [hn,hn']
    exact ⟨2,le_rfl,hn⟩
  refine ⟨_,_,eqn_val.mpr (along_mem_line a b t),?_⟩
  rw [OrchardPlane.product_val,he U,he V,hu,hv,mul_zero,zero_add,mul_zero,add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith only [ht]) hu')
    (mul_ne_zero (by linarith only [ht]) hv')) hw'

private theorem triple_escape {u v w : Point}
    (_h₁ : Regular S u v w) (_h₂ : Regular S d e f) (_h₃ : Regular S g h i)
    (ha : a ∈ line u v) (hb : b ∈ line d e)
    (ha' : a ∉ line d e) (hb' : b ∉ line u v)
    (hz : a ∉ line g h ∨ b ∉ line g h) :
    escapes (eqn a b) (product (eqn u v) (eqn d e) (eqn g h)) := by
  apply escape_pair (eqn_val.mpr ha) (eqn_val.mpr hb)
  · exact mt eqn_val.mp hb'
  · exact mt eqn_val.mp ha'
  exact hz.imp (mt eqn_val.mp) (mt eqn_val.mp)

set_option maxHeartbeats 1500000 in
theorem open_grid (r₁ : Regular S a b c) (r₂ : Regular S d e f) (r₃ : Regular S g h i)
    (u : Regular S a d g) (v : Regular S b e h) (w : Regular S c f z)
    (hd : [a,b,c,d,e,f,g,h,i].Nodup) (hf : F.full) (hc : 10 ≤ (zeroSet S F).card)
    (hz : ∀ t ∈ [a,b,c,d,e,f,g,h,i], ZeroAt F t) : i = z := by
  have hn := hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hn
  let P := product (eqn a b) (eqn d e) (eqn g h)
  let Q := product (eqn a d) (eqn b e) (eqn c f)
  have hp : OrchardPlane.inPencil P Q F := by
    apply OrchardPlane.split_pencil OrchardPlane.many_ordered r₁.valid r₂.valid r₃.valid
      (OrchardPlane.product_full OrchardPlane.many_ordered u.valid v.valid w.valid)
      _ _ _ [a,b,c,d,e,f,g,h] _ (le_refl _) _
    · apply triple_escape u v w (left_mem_line _ _) (left_mem_line _ _)
      · rw [v.mem_iff r₁.p_mem]; grind
      · rw [u.mem_iff r₁.q_mem]; grind
      · rw [w.mem_iff r₁.p_mem,w.mem_iff r₁.q_mem]; grind
    · apply triple_escape u v w (right_mem_line _ _) (right_mem_line _ _)
      · rw [v.mem_iff r₂.p_mem]; grind
      · rw [u.mem_iff r₂.q_mem]; grind
      · rw [w.mem_iff r₂.p_mem,w.mem_iff r₂.q_mem]; grind
    · apply triple_escape u v w u.col v.col
      · rw [v.mem_iff r₃.p_mem]; grind
      · rw [u.mem_iff r₃.q_mem]; grind
      · rw [w.mem_iff r₃.p_mem,w.mem_iff r₃.q_mem]; grind
    · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,not_or]
      grind
    intro t ht
    have ht' : t ∈ [a,b,c,d,e,f,g,h,i] := by
      simp only [List.mem_cons,List.not_mem_nil] at ht ⊢
      grind
    refine ⟨?_,?_,hz _ ht'⟩
    · apply onThree.zero
      rw [onThree,eqn_val,eqn_val,eqn_val]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [.inl (left_mem_line _ _),.inl (right_mem_line _ _),.inl r₁.col,
        .inr (.inl (left_mem_line _ _)),.inr (.inl (right_mem_line _ _)),.inr (.inl r₂.col),
        .inr (.inr (left_mem_line _ _)),.inr (.inr (right_mem_line _ _))]
    · apply onThree.zero
      rw [onThree,eqn_val,eqn_val,eqn_val]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [.inl (left_mem_line _ _),.inr (.inl (left_mem_line _ _)),
        .inr (.inr (left_mem_line _ _)),.inl (right_mem_line _ _),
        .inr (.inl (right_mem_line _ _)),.inr (.inr (right_mem_line _ _)),
        .inl u.col,.inr (.inl v.col)]
  obtain ⟨s,t,he⟩ := hp
  have ht : t ≠ 0 := by
    intro h
    subst t
    have hn : s ≠ 0 := by
      obtain ⟨x,y,hxy⟩ := full_nonzero hf
      intro hs
      rw [he,hs,zero_mul,zero_mul,zero_add] at hxy
      exact hxy rfl
    have sub : zeroSet S F ⊆ pointsOn S (line a b) ∪ pointsOn S (line d e) ∪
        pointsOn S (line g h) := by
      intro x hx
      obtain ⟨hs,hx⟩ := mem_zeroSet.mp hx
      rw [he,zero_mul,add_zero,mul_eq_zero_iff_left hn] at hx
      simp only [P,OrchardPlane.product_val,mul_eq_zero,eqn_val] at hx
      simpa only [mem_union,mem_pointsOn,hs,true_and] using hx
    have := card_le_card sub
    have := card_union_le (pointsOn S (line a b)) (pointsOn S (line d e))
    have := card_union_le (pointsOn S (line a b) ∪ pointsOn S (line d e)) (pointsOn S (line g h))
    have := r₁.card
    have := r₂.card
    have := r₃.card
    omega
  have hi := hz i (by simp)
  have hi' : P.value i.1 i.2 = 0 := onThree.zero (.inr (.inr (eqn_val.mpr r₃.col)))
  rw [ZeroAt,he,hi',mul_zero,zero_add,mul_eq_zero_iff_left ht] at hi
  simp only [Q,OrchardPlane.product_val,mul_eq_zero,eqn_val,u.mem_iff r₃.r_mem,v.mem_iff r₃.r_mem,
    w.mem_iff r₃.r_mem] at hi
  grind

end Orchard.RealRows.Regular

#print axioms Orchard.RealRows.Regular.open_grid
