import Orchard.Melchior
import Orchard.StripRun

/-!
# Crossing a chamber side at a triple intersection

In the antipodal arrangement the two chambers sharing an open wall
differ in exactly one sign. The next wall through a regular endpoint
is the third line of the triple there.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

def flip (A : Finset Point) (p : Point) := if p ∈ A then A.erase p else insert p A

def Tri (S A : Finset Point) : Prop := A ∈ chambers S ∧ (sides S A).card = 3

variable {S A : Finset Point} {p q r : Point} {x : V}

@[simp] theorem mem_flip_self : p ∈ flip A p ↔ p ∉ A := by
  by_cases h : p ∈ A <;> simp [flip,h]

theorem mem_flip (h : q ≠ p) : q ∈ flip A p ↔ q ∈ A := by
  by_cases h' : p ∈ A <;> simp [flip,h,h']

@[simp] theorem flip_flip (A : Finset Point) (p : Point) : flip (flip A p) p = A := by
  ext q
  by_cases he : q = p
  · subst q; simp
  rw [mem_flip he,mem_flip he]

theorem flip_comm (A : Finset Point) (p q : Point) :
    flip (flip A p) q = flip (flip A q) p := by
  by_cases hpq : p = q
  · subst q; rfl
  ext r
  by_cases h : r = p
  · subst r; simp [mem_flip hpq]
  rw [mem_flip h]
  by_cases h' : r = q
  · subst r; simp [mem_flip h]
  rw [mem_flip h',mem_flip h,mem_flip h']

theorem signed_flip (A : Finset Point) (p : Point) (x : V) :
    signed (flip A p) p x = -signed A p x := by
  by_cases he : p ∈ A <;> simp [signed,he]

theorem flip_chamber (hp : p ∈ sides S A) : flip A p ∈ chambers S := by
  unfold flip
  split
  · exact (adjacent hp).1
  · exact (adjacent hp).2

theorem flip_side (hp : p ∈ sides S A) : p ∈ sides S (flip A p) := by
  obtain ⟨hs,hw⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs,?_⟩
  rwa [show (flip A p).erase p = A.erase p from by
    ext q
    by_cases he : q = p
    · subst q; simp
    simp only [mem_erase,mem_flip he]]

theorem Weak.flip (h : Weak S A x) (hp : val p x = 0) : Weak S (Dual.flip A p) x := by
  intro q hq
  by_cases he : q = p
  · subst q; exact (signed_zero.mpr hp).ge
  rw [signed_congr (mem_flip he)]
  exact h q hq

/-- A vertex of the closed cone on p must be on a second side. -/
theorem second_side (ha : A ∈ chambers S) (hw : Weak S A x) (hp : val p x = 0)
    (hq : val q x = 0) (hn : q ≠ p) (hm : q ∈ S) :
    ∃ r ∈ sides S A, r ≠ p ∧ val r x = 0 := by
  by_contra! h
  have hs : Strict ((sides S A).erase p) A x := by
    intro t ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    exact lt_of_le_of_ne (hw t (sides_subset _ _ ht)) fun he =>
      h t ht hne (signed_zero.mp he.symm)
  exact ((defines_sides ha).lift hp hs).ne (mem_erase.mpr ⟨hn,hm⟩) hq

theorem Tri.third (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hne : p ≠ q) : ∃ r ∈ sides S A, r ≠ p ∧ r ≠ q ∧
      ∀ t ∈ sides S A, t = p ∨ t = q ∨ t = r := by
  have hq' := mem_erase.mpr ⟨hne.symm,hq⟩
  have hc : (((sides S A).erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hq',card_erase_of_mem hp,h.2]
  obtain ⟨r,hr⟩ := card_eq_one.mp hc
  have hm : r ∈ ((sides S A).erase p).erase q := hr.symm ▸ mem_singleton_self r
  obtain ⟨he,h'⟩ := mem_erase.mp hm
  obtain ⟨he',h'⟩ := mem_erase.mp h'
  refine ⟨r,h',he',he,?_⟩
  intro t ht
  by_cases h₁ : t = p
  · exact Or.inl h₁
  by_cases h₂ : t = q
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (mem_singleton.mp
    (hr ▸ (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,ht⟩⟩))))

theorem Tri.vertex (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hne : p ≠ q) : Weak S A (cross p q) ∨ Weak S A (opposite (cross p q)) := by
  obtain ⟨r,_,_,_,hr⟩ := h.third hp hq hne
  have hv (x : V) (hon : On {p,q} x) (hpos : 0 ≤ signed A r x) : Weak S A x := by
    apply (defines_sides h.1).2
    intro t ht
    rcases hr t ht with rfl|rfl|rfl
    · exact (signed_zero.mpr (hon _ (by simp))).ge
    · exact (signed_zero.mpr (hon _ (by simp))).ge
    · exact hpos
  rcases le_total 0 (signed A r (cross p q)) with he | he
  · exact Or.inl (hv _ (cross_on p q) he)
  · exact Or.inr (hv _ ((cross_on p q).mix (cross_on p q) _ _) (by
      simpa [opposite,signed_mix] using he))

theorem zero_third (hp : val p x = 0) (hq : val q x = 0)
    (hpq : p ≠ q) (hr : r ∈ line p q) : val r x = 0 := by
  have hon : On {p,q} x := by
    intro t ht
    rcases mem_insert.mp ht with rfl|he
    · exact hp
    · rwa [mem_singleton.mp he]
  obtain ⟨_,hs⟩ := hon.scale_cross hpq
  rw [hs,cross_zero.mpr hr,mul_zero]

theorem not_both (ha : A ∈ chambers S) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hr : Regular S p q r) : q ∉ sides S (flip A p) := by
  intro hq'
  obtain ⟨x,hx,hs⟩ := (mem_sides (mem_chambers.mp ha).1 hr.q_mem).mp hq
  obtain ⟨y,hy,ht⟩ := (mem_sides (mem_chambers.mp (flip_chamber hp)).1 hr.q_mem).mp hq'
  have hp' := mem_erase.mpr ⟨hr.pq,hr.p_mem⟩
  have h₁ := hs p hp'
  have h₂ := ht p hp'
  let z := mix x y (signed (flip A p) p y) (signed A p x)
  have hpz : val p z = 0 := (signed_zero (A := A)).mp (by
    unfold z
    rw [signed_mix,signed_flip]; ring1)
  have hqz : val q z = 0 := by simp only [z,val_mix,hx,hy,mul_zero,add_zero]
  have hr' := mem_erase.mpr ⟨hr.qr.symm,hr.r_mem⟩
  have h₃ := ht r hr'
  rw [signed_congr (mem_flip hr.pr.symm)] at h₃
  have h₄ : 0 < signed A r z := by
    unfold z
    rw [signed_mix]
    exact add_pos (mul_pos h₂ (hs r hr')) (mul_pos h₁ h₃)
  exact h₄.ne' (signed_zero.mpr (zero_third hpz hqz hr.pq hr.col))

theorem Tri.rotate (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hr : Regular S p q r) : r ∈ sides S (flip A p) := by
  obtain ⟨x,hx,he⟩ : ∃ x, Weak S A x ∧ ∀ t, val t x = 0 ↔ t ∈ line p q := by
    rcases h.vertex hp hq hr.pq with hw|hw
    · exact ⟨_,hw,fun _ => cross_zero⟩
    · exact ⟨_,hw,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  have hp' := (he p).mpr (left_mem_line _ _)
  obtain ⟨t,ht,htp,ht'⟩ := second_side (flip_chamber hp) (hx.flip hp') hp'
    ((he q).mpr (right_mem_line _ _)) hr.pq.symm hr.q_mem
  rcases (hr.mem_iff (sides_subset _ _ ht)).mp ((he t).mp ht') with h₁ | h₂ | rfl
  · exact (htp h₁).elim
  · exact (not_both h.1 hp hq hr (h₂ ▸ ht)).elim
  exact ht

end Orchard.Dual

#print axioms Orchard.Dual.second_side
#print axioms Orchard.Dual.Tri.vertex
#print axioms Orchard.Dual.not_both
#print axioms Orchard.Dual.Tri.rotate
