import Orchard.MutualSigns

/-!
# Paths of adjacent directions

The central directions are distinct. An original that avoids an
interval of the strip has constant separation from an external
point, while the first interior partner witnesses a change.
-/

noncomputable section
namespace Orchard.RealRows.Run.Valid

open Orchard.Dual (Spans same same_base same_jump)

variable {S : Finset Point} {p x y : Point} {i j : ℕ} {d : Run}
  (h : d.Valid S p)
include h

theorem away (hi : i < d.m) (hj : j < d.m) (hn : i ≠ j) :
    d.q i ∉ line p (d.q j) := by
  rw [(h.central _ hj).mem_iff (h.central _ hi).q_mem]
  exact not_or.mpr ⟨(h.central _ hi).pq.symm,not_or.mpr ⟨h.q_ne hi hj hn,h.qr_ne hi hj⟩⟩

variable (hs : Spans S) (ht : d.Traced S p) (ha : x ∈ S)
  (hx : ∀ k, k < d.m → x ∉ line p (d.q k))
include hs ht ha hx

theorem same_next (hb : y ∈ S) (hi : i+1 < d.m)
    (hy : y ∉ line p (d.q i)) (hy' : y ∉ line p (d.q (i+1))) :
    same p (d.q i) x y ↔ same p (d.q (i+1)) x y :=
  same_base hs (ht i hi).2 (h.central _ hi).pq (h.direction hi)
    ha hb (hx i (by omega)) hy (hx _ hi) hy'

theorem same_path (hb : y ∈ S) (hi : i ≤ j) (hj : j < d.m)
    (hy : ∀ k, i ≤ k → k ≤ j → y ∉ line p (d.q k)) :
    same p (d.q i) x y ↔ same p (d.q j) x y := by
  induction j,hi using Nat.le_induction with
  | base => rfl
  | succ j hj' ih =>
    exact (ih (by omega) (fun k hk hk' => hy k hk (by omega))).trans
      (h.same_next hs ht ha hx hb hj (hy _ hj' (by omega)) (hy _ (by omega) le_rfl))

theorem jump_path (hi : i+1 < j) (hj : j < d.m) :
    same p (d.q i) x (d.q (i+1)) ↔ ¬same p (d.q j) x (d.q (i+1)) := by
  have ha₀ : i < d.m := by omega
  have ha₁ : i+1 < d.m := by omega
  have ha₂ : i+2 < d.m := by omega
  have h₁ := h.same_next hs ht ha hx (h.central _ ha₂).q_mem ha₁
    (h.away ha₂ ha₀ (by omega)) (h.away ha₂ ha₁ (by omega))
  have h₂ := h.same_next hs ht ha hx (h.central _ ha₀).q_mem ha₂
    (h.away ha₀ ha₁ (by omega)) (h.away ha₀ ha₂ (by omega))
  have ht' := same_jump (h.away ha₂ ha₀ (by omega)) (h.away ha₁ ha₀ (by omega))
    (h.away ha₁ ha₂ (by omega)) h₁ h₂
  exact ht'.trans (not_congr (h.same_path hs ht ha hx (h.central _ ha₁).q_mem
    (show i+2 ≤ j by omega) hj (fun k hk hk' => h.away ha₁ (by omega) (by omega))))

end Orchard.RealRows.Run.Valid

#print axioms Orchard.RealRows.Run.Valid.same_path
#print axioms Orchard.RealRows.Run.Valid.jump_path
