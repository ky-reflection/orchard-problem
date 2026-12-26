import research.phase86.Chronology

/- A first or last occurrence is a sufficient cut for each colour.
No assumption about the colours in unmarked columns is used. -/
noncomputable section
namespace OrchardAudit86.Sweep
open Finset
open scoped Classical

structure Record (A : Type) (T : Type*) where
  allowed : A → Finset T
  alive : A → ℕ → Prop
  atTime : A → ℕ → T
  valid : ∀ a i, alive a i → atTime a i ∈ allowed a
  nested : ∀ a i j k l, i < j → j < k → k < l →
    alive a i → alive a j → alive a k → alive a l →
    atTime a i = atTime a k → atTime a j = atTime a l → atTime a j = atTime a k

namespace Record
variable {A : Type} {T : Type*} (r : Record A T)

def past (a : A) (i : ℕ) :=
  (r.allowed a).filter fun t => ∃ j ≤ i, r.alive a j ∧ r.atTime a j = t
def gone (a : A) (i : ℕ) :=
  (r.allowed a).filter fun t => ¬∃ j ≥ i, r.alive a j ∧ r.atTime a j = t
def clock (a : A) (i : ℕ) := (r.past a i).card + (r.gone a i).card

theorem bound (a i) : r.clock a i ≤ 2*(r.allowed a).card := by
  rw [two_mul]
  exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

theorem grows (a : A) {i j : ℕ} (h : i ≤ j) :
    r.past a i ⊆ r.past a j ∧ r.gone a i ⊆ r.gone a j := by
  constructor
  · intro t ht
    obtain ⟨ht,k,hk,h₁,h₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,k,hk.trans h,h₁,h₂⟩
  · intro t ht
    obtain ⟨ht,h₀⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht,?_⟩
    rintro ⟨k,hk,h₁,h₂⟩
    exact h₀ ⟨k,h.trans hk,h₁,h₂⟩

theorem increasing (a : A) : Monotone (r.clock a) := by
  intro i j h
  obtain ⟨h₀,h₁⟩ := r.grows a h
  exact Nat.add_le_add (card_le_card h₀) (card_le_card h₁)

theorem constancy (a : A) {i j : ℕ} (hi : r.alive a i) (hj : r.alive a j)
    (h : r.clock a i = r.clock a j) : r.atTime a i = r.atTime a j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (le_of_not_ge hle)).symm
  by_contra ne
  obtain ⟨p,g⟩ := r.grows a hle
  have hp := card_le_card p
  have hg := card_le_card g
  unfold clock at h
  have ep := eq_of_subset_of_card_le p (by omega)
  have eg := eq_of_subset_of_card_le g (by omega)
  have p₀ : r.atTime a j ∈ r.past a i := by
    rw [ep]
    exact mem_filter.mpr ⟨r.valid _ _ hj, j, le_rfl,hj,rfl⟩
  obtain ⟨_,u,hu,au,eu⟩ := mem_filter.mp p₀
  have g₀ : ∃ v ≥ j, r.alive a v ∧ r.atTime a v = r.atTime a i := by
    by_contra q
    have m : r.atTime a i ∈ r.gone a j := mem_filter.mpr ⟨r.valid _ _ hi,q⟩
    rw [← eg] at m
    exact (mem_filter.mp m).2 ⟨i,le_rfl,hi,rfl⟩
  obtain ⟨v,hv,av,ev⟩ := g₀
  exact ne (r.nested a u i j v (hu.lt_of_ne (fun e => ne (e ▸ eu)))
    (hle.lt_of_ne (fun e => ne (congrArg _ e)))
    (hv.lt_of_ne (fun e => ne (ev.symm.trans (congrArg _ e.symm)))) au hi hj av eu ev.symm)

end Record
#print axioms Record.bound
#print axioms Record.increasing
#print axioms Record.constancy
end OrchardAudit86.Sweep
