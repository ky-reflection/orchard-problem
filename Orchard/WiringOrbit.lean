import Orchard.WiringStrict
import Orchard.WiringKernelProof

/-!
# Reading the finite orbit as indexed real wires

Each digit refers to the original lexicographic enumeration. Dividing
that digit by two gives the rank of its doubled primary fibre. Local
move selection therefore uses only the extracted digits, even for
arbitrary real coordinates.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {X Y : α → ℝ} {u v : ℕ → α} {i j : ℕ}

theorem Indexed.pair_value (h : Indexed T (Before X Y) u)
    (hx : Twice T X) (ht : T.card = 16) (hi : i < 16) :
    X (u i) = X (u (2*(i/2))) := by
  have h₁ := h.paired (m := 8) hx ht (show i/2 < 8 by omega)
  by_cases he : i = 2*(i/2)
  · exact congrArg (fun a => X (u a)) he
  exact (congrArg (fun a => X (u a)) (show i = 2*(i/2)+1 by omega)).trans h₁.symm

theorem Indexed.column_lt (h : Indexed T (Before X Y) u)
    (hx : Twice T X) (ht : T.card = 16) (hi : i < 16) (hj : j < 16) :
    X (u i) < X (u j) ↔ i/2 < j/2 := by
  constructor
  · intro he
    have hh := (h.order i (by omega) j (by omega)).mp (.inl he)
    have hn : i/2 ≠ j/2 := by
      intro e
      rw [h.pair_value hx ht hi,h.pair_value hx ht hj,e] at he
      exact lt_irrefl _ he
    omega
  intro he
  rcases (h.order i (by omega) j (by omega)).mpr (by omega) with hl|hl
  · exact hl
  have ha : 2*(i/2) < T.card := by omega
  have hb : 2*(i/2)+1 < T.card := by omega
  have hc : j < T.card := by omega
  let A := T.filter fun a => X a = X (u i)
  have h₁ := (h.pair_value hx ht hi).symm
  have h₂ := (h.paired (m := 8) hx ht (show i/2 < 8 by omega)).symm.trans h₁
  have h₃ : 2 < A.card := two_lt_card.mpr
    ⟨_,mem_filter.mpr ⟨h.inside _ ha,h₁⟩,_,mem_filter.mpr ⟨h.inside _ hb,h₂⟩,
      _,mem_filter.mpr ⟨h.inside _ hc,hl.1.symm⟩,
      fun e => (show 2*(i/2) ≠ 2*(i/2)+1 by omega) (h.inject ha hb e),
      fun e => (show 2*(i/2) ≠ j by omega) (h.inject ha hc e),
      fun e => (show 2*(i/2)+1 ≠ j by omega) (h.inject hb hc e)⟩
  exact False.elim (h₃.ne (hx _ (h.inside i (by omega))).symm)

namespace Orbit

variable {rows terms : ℕ → ℕ} {w s k d : ℕ}

def Tracks (u v : ℕ → α) (w : ℕ) : Prop := ∀ i < 16, v i = u (digit w i)

theorem Tracks.lt (he : Tracks u v w) (h : Indexed T (Before X Y) u)
    (hx : Twice T X) (ht : T.card = 16) (hi : i < 16) (hj : j < 16) :
    X (v i) < X (v j) ↔ column w i < column w j := by
  rw [he _ hi,he _ hj]
  exact h.column_lt hx ht (digit_lt _ _) (digit_lt _ _)

theorem Tracks.step (he : Tracks u v (state rows s))
    (hw : checkWindow rows s j = true) (h : Indexed T (Before X Y) u)
    (hx : Twice T X) (ht : T.card = 16) (hj : j < 7)
    (ha : Allowed X v j k d) :
    next rows s j < count ∧
      Tracks u (fun i => v (mirror k d i)) (state rows (next rows s j)) := by
  have hm : checkMove rows s j k d = true := by
    unfold Allowed at ha
    simp only at ha
    have hf {a b : ℕ} (ha : a < 16) (hb : b < 16) := he.lt h hx ht ha hb
    rw [hf (by omega : 2*j+1 < 16) (by omega : 2*j+2 < 16),
      hf (by omega : 2*j < 16) (by omega : 2*j+1 < 16),
      hf (by omega : 2*j+2 < 16) (by omega : 2*j+3 < 16),
      hf (by omega : 2*j < 16) (by omega : 2*j+2 < 16),
      hf (by omega : 2*j+1 < 16) (by omega : 2*j+3 < 16),
      hf (by omega : 2*j < 16) (by omega : 2*j+3 < 16)] at ha
    obtain ⟨hbc,hc⟩ := ha
    rcases hc with ⟨rfl,rfl,h₁,h₂,h₃,h₄⟩|⟨rfl,rfl,h₁,h₂,h₃⟩|⟨rfl,rfl,h₁,h₂,h₃⟩
    · simpa [checkWindow,hbc,h₁,h₂,h₃,h₄] using hw
    · simpa [checkWindow,hbc,h₁,h₂,h₃] using hw
    simpa [checkWindow,hbc,h₁,h₂,h₃] using hw
  have hd : d = 2 ∨ d = 3 := by unfold Allowed at ha; grind
  have hk : k+d ≤ 16 := by unfold Allowed at ha; grind
  simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq] at hm
  refine ⟨hm.1,?_⟩
  intro i hi
  exact (he _ (mirror_mem hk hi)).trans (congrArg u (digit_exchange hm.2 hd i).symm)

theorem Tracks.final (he : Tracks u v (state rows s)) (hc : Closed rows terms) (hs : s < count)
    (h : Indexed T (Before X Y) u) (hx : Twice T X) (ht : T.card = 16)
    (hy : Twice T Y) (hv : Indexed T (Before Y X) v) :
    ∃ r < ends, Tracks u v (terms r) := by
  have hf : complete (state rows s) = true := by
    apply true_all
    intro i hi
    apply decide_eq_true
    apply (he.lt h hx ht (by omega : 2*i < 16) (by omega : 2*i+1 < 16)).mp
    have hy' := hv.paired (m := 8) hy ht hi
    have hb := (hv.order (2*i) (by omega) (2*i+1) (by omega)).mpr (by omega)
    unfold Before at hb
    grind
  have hn := (Bool.and_eq_true _ _ |>.mp (hc.verified s (Nat.zero_le _) hs)).2
  simp only [hf,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hn
  exact ⟨_,hn.1,hn.2.symm ▸ he⟩

end Orbit
end Orchard.Wiring

#print axioms Orchard.Wiring.Orbit.Tracks.step
#print axioms Orchard.Wiring.Orbit.Tracks.final
