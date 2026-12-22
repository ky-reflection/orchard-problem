import Orchard.ArcChain

/-!
# Enlarging a first contact to any partner on its string

An initial unused interval reaches one string, then runs along
that entire string before it can meet the other one.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X Z : Finset G} {P Q R δ : G}
  {S W : Finset Point} {p : Point} {κ : G} {g : Point → G}
  {d : Run} {i j k m : ℕ}

private theorem following {f : ℕ → G}
    (hg : ∀ t < k, P+t • δ ∈ X \ Z) (he : ∀ t < m, P+(k+t) • δ = f t)
    (hf : ∀ t < m, f t ∈ X ∧ f t ∈ Z)
    (hn : ∀ t < i, f t ≠ f i) (hi : i < m)
    (hr : ∀ t < m, f t ≠ R) (hc : R ∈ Z) :
    Arm X P (f i) δ (k+i) ∧ ∀ t ≤ k+i, P+t • δ ≠ R := by
  have h₁ (t : ℕ) (ht : k ≤ t) (ht' : t ≤ k+i) : P+t • δ = f (t-k) := by
    have hh := he (t-k) (by omega)
    rwa [Nat.add_sub_of_le ht] at hh
  refine ⟨⟨he i hi,?_,?_⟩,?_⟩
  · intro t ht
    by_cases hk : t < k
    · exact (mem_sdiff.mp (hg t hk)).1
    rw [h₁ t (by omega) ht]
    exact (hf _ (by omega)).1
  · intro t ht
    by_cases hk : t < k
    · exact fun h => (mem_sdiff.mp (hg t hk)).2 (h.symm ▸ (hf i hi).2)
    rw [h₁ t (by omega) ht.le]
    exact hn _ (by omega)
  intro t ht
  by_cases hk : t < k
  · exact fun h => (mem_sdiff.mp (hg t hk)).2 (h.symm ▸ hc)
  rw [h₁ t (by omega) ht]
  exact hr _ (by omega)

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem first_contact (hg : Gap d W p g k) (he : g p + k • d.delta p g = g (d.q 0))
    (hi : i < d.m) (hj : j < d.m) :
    Arm (W.image g) (g p) (g (d.q i)) (d.delta p g) (k+i) ∧
    ∀ t ≤ k+i, g p+t • d.delta p g ≠ g (d.r j) := by
  refine following (f := fun i => g (d.q i)) (Z := d.partners.image g) hg.inside ?_ ?_ ?_ hi
    (fun _ ht => h.first_second_ne ht hj) (mem_image_of_mem _ (Run.r_mem hj))
  · intro t ht
    have hh := h.first_translate (i := 0) (t := t) (by omega)
    rwa [zero_add,← he,add_assoc,← add_smul,eq_comm] at hh
  · intro t ht
    exact ⟨mem_image_of_mem _ (h.first ht),mem_image_of_mem _ (Run.q_mem ht)⟩
  intro t ht hh
  exact h.valid.q_ne (by omega) hi (by omega) (h.model.inj (h.first (by omega)) (h.first hi) hh)

theorem last_contact (hg : Gap d W p g k)
    (he : g p + k • d.delta p g = g (d.r (d.m-1)))
    (hij : i+j+1 = d.m) {s : ℕ} (hs : s < d.m) :
    Arm (W.image g) (g p) (g (d.r i)) (d.delta p g) (k+j) ∧
    ∀ t ≤ k+j, g p+t • d.delta p g ≠ g (d.q s) := by
  have hh : d.m-1-j = i := by omega
  let f := fun t => g (d.r (d.m-1-t))
  have hf : f j = g (d.r i) := by dsimp only [f]; rw [hh]
  rw [← hf]
  refine following (f := f) (Z := d.partners.image g) hg.inside ?_ ?_ ?_
    (by omega : j < d.m) (fun _ _ => (h.first_second_ne hs (by omega)).symm)
    (mem_image_of_mem _ (Run.q_mem hs))
  · intro t ht
    have hu := h.second_translate (i := d.m-1-t) (t := t) (by omega)
    rw [show d.m-1-t+t=d.m-1 by omega,← he] at hu
    rw [add_smul,← add_assoc]
    exact eq_sub_iff_add_eq.mp hu
  · intro t ht
    exact ⟨mem_image_of_mem _ (h.second (by omega)),mem_image_of_mem _ (Run.r_mem (by omega))⟩
  intro t ht ht'
  exact h.valid.r_ne (i := d.m-1-t) (j := d.m-1-j) (by omega) (by omega) (by omega)
    (h.model.inj (h.second (by omega)) (h.second (by omega)) ht')

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.first_contact
#print axioms Orchard.RealRows.Labelled.last_contact
