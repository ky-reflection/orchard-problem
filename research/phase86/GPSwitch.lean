import research.phase86.GP

/-! Phase 8.6, linearized leaf order. Each actual color change is either
the last occurrence of its left color or the first of its right color.
The indices throughout are in the layer before any boundary deletions. -/
namespace OrchardAudit86.GP

open Finset
noncomputable section
variable {I A X : Type*}

def NonAlternating (N : A → ℕ) (col : A → ℕ → X) : Prop :=
  ∀ a i j k l, i < j → j < k → k < l → l < N a →
    col a i = col a k → col a j = col a l → col a i = col a j

theorem switch_extreme {N : A → ℕ} {col : A → ℕ → X}
    (ha : NonAlternating N col) {a : A} {k : ℕ}
    (hs : col a k ≠ col a (k+1)) :
    (∀ j, k < j → j < N a → col a j ≠ col a k) ∨
    (∀ i, i < k+1 → col a i ≠ col a (k+1)) := by
  by_cases h : ∀ j, k < j → j < N a → col a j ≠ col a k
  · exact .inl h
  right
  push Not at h
  obtain ⟨j,hj,hn,he⟩ := h
  intro i hi hei
  have hj' : k+1 < j := by
    by_contra! h'
    have h'' : j = k+1 := by omega
    rw [h''] at he
    exact hs he.symm
  have hi' : i < k := by
    by_contra! h'
    have h'' : i = k := by omega
    rw [h''] at hei
    exact hs hei
  exact hs ((ha a i k (k+1) j hi' (by omega) hj' hn hei he.symm).symm.trans hei)

/-- A mixed (cell,label) selects one adjacent change in the original layer.
Disjointness of open cells implies that different cells cannot select the
same gap on an anchor. The incidence set is an input for an ST estimate. -/
structure Switches (I A X : Type*) where
  mixed : Finset (I × A)
  inc : Finset (A × X)
  N : A → ℕ
  col : A → ℕ → X
  idx : I × A → ℕ
  nonalt : NonAlternating N col
  active : ∀ u ∈ mixed, idx u + 1 < N u.2
  change : ∀ u ∈ mixed, col u.2 (idx u) ≠ col u.2 (idx u+1)
  incidence : ∀ a j, j < N a → (a,col a j) ∈ inc
  exclusive : ∀ u ∈ mixed, ∀ v ∈ mixed, u.2 = v.2 → idx u = idx v → u = v

namespace Switches
variable (g : Switches I A X)

def last (u : I × A) :=
  ∀ j, g.idx u < j → j < g.N u.2 → g.col u.2 j ≠ g.col u.2 (g.idx u)

open Classical in
def code (u : I × A) : (A × X) × Bool :=
  if g.last u then ((u.2,g.col u.2 (g.idx u)),false)
  else ((u.2,g.col u.2 (g.idx u+1)),true)

theorem code_mem (u : I × A) (hu : u ∈ g.mixed) :
    g.code u ∈ g.inc ×ˢ ({false,true} : Finset Bool) := by
  have h := g.active u hu
  unfold code
  split
  · exact mem_product.mpr ⟨g.incidence _ _ (by omega), by simp⟩
  · exact mem_product.mpr ⟨g.incidence _ _ h, by simp⟩

theorem code_inj (u : I × A) (hu : u ∈ g.mixed)
    (v : I × A) (hv : v ∈ g.mixed) (he : g.code u = g.code v) : u = v := by
  have hu' := g.active u hu
  have hv' := g.active v hv
  unfold code at he
  split at he <;> rename_i lu <;> split at he <;> rename_i lv <;> simp at he
  · obtain ⟨ha,hc⟩ := he
    apply g.exclusive u hu v hv ha
    rcases lt_trichotomy (g.idx u) (g.idx v) with h|h|h
    · apply False.elim
      apply lu (g.idx v) h (by rw [ha]; omega)
      rw [hc,ha]
    · exact h
    · apply False.elim
      apply lv (g.idx u) h (by rw [← ha]; omega)
      rw [← hc,ha]
  · obtain ⟨ha,hc⟩ := he
    apply g.exclusive u hu v hv ha
    have fu := (switch_extreme g.nonalt (g.change u hu)).resolve_left lu
    have fv := (switch_extreme g.nonalt (g.change v hv)).resolve_left lv
    rcases lt_trichotomy (g.idx u) (g.idx v) with h|h|h
    · apply False.elim
      apply fv (g.idx u+1) (by omega)
      rw [← hc,ha]
    · exact h
    · apply False.elim
      apply fu (g.idx v+1) (by omega)
      rw [hc,ha]

theorem count : g.mixed.card ≤ 2*g.inc.card := by
  have h := card_le_card_of_injOn (s := g.mixed) g.code
    (fun u hu => g.code_mem u hu) (fun u hu v hv => g.code_inj u hu v hv)
  simpa [card_product,mul_comm] using h

end Switches

#print axioms switch_extreme
#print axioms Switches.code_mem
#print axioms Switches.code_inj
#print axioms Switches.count

end
end OrchardAudit86.GP
