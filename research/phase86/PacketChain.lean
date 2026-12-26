import research.phase86.PacketSplit
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

def Ladder (T : Finset Point) (f : Point → ℝ) (up : Bool) (k n : ℕ) : Prop :=
  ∃ F : ℕ → Finset Point,
    (∀ i < n, F i ⊆ T ∧ k ≤ (F i).card) ∧
    ∀ i j : ℕ, i < j → j < n → Apart f up (F i) (F j)

variable {U V T : Finset Point} {k n : ℕ} {f : Point → ℝ} {up : Bool}

theorem Ladder.mono (h : Ladder U f up k n) (e : U ⊆ T) : Ladder T f up k n := by
  obtain ⟨F,a,b⟩ := h
  exact ⟨F,fun i hi => ⟨(a i hi).1.trans e,(a i hi).2⟩,b⟩

theorem Ladder.double (u : U ⊆ T) (v : V ⊆ T) (h : Apart f up U V)
    (a : Ladder U f up k n) (b : Ladder V f up k n) :
    Ladder T f up k (n*2) := by
  obtain ⟨F,p,q⟩ := a
  obtain ⟨G,r,s⟩ := b
  refine ⟨fun i => if i < n then F i else G (i-n),?_,?_⟩
  · intro i hi
    dsimp only; split_ifs with e
    · exact ⟨(p _ e).1.trans u,(p _ e).2⟩
    have l := r (i-n) (by omega)
    exact ⟨l.1.trans v,l.2⟩
  intro i j ij hj
  dsimp only; split_ifs with e d
  · exact q i j ij d
  · intro x hx y hy
    exact h _ ((p i e).1 hx) _ ((r (j-n) (by omega)).1 hy)
  · omega
  exact s _ _ (by omega) (by omega)

theorem single (f : Point → ℝ) (up) (h : k ≤ T.card) : Ladder T f up k (2^0) :=
  ⟨fun _ => T,fun _ _ => ⟨Subset.rfl,h⟩,fun _ _ _ _ => by norm_num at *; omega⟩

theorem monotone_boxes (hx : TwiceAtMost T abscissa) (hy : TwiceAtMost T f)
    (i j : ℕ) (size : 4^(i+j)*(k+3) ≤ T.card+3) :
    Ladder T f true k (2^i) ∨ Ladder T f false k (2^j) := by
  induction i generalizing j T with
  | zero => exact .inl (single _ _ (by have := Nat.le_mul_of_pos_left (k+3)
                                         (show 0 < 4^(0+j) by positivity); omega))
  | succ i ih =>
    induction j generalizing T with
    | zero => exact .inr (single _ _ (by have := Nat.le_mul_of_pos_left (k+3)
                                          (show 0 < 4^(i+1+0) by positivity); omega))
    | succ j jh =>
      let m := 4^(i+j+1)*(k+3)-3
      have a : 3 ≤ 4^(i+j+1)*(k+3) := by
        have := Nat.le_mul_of_pos_left (k+3) (show 0 < 4^(i+j+1) by positivity)
        omega
      have b : 4*m+9 ≤ T.card := by
        rw [show i+1+(j+1) = i+j+1+1 by omega,pow_succ,mul_comm _ 4,mul_assoc] at size
        unfold m
        omega
      obtain ⟨U,V,d,u,v,r,s,w⟩ := split_box hx hy b
      cases d
      · rw [show i+1+j = i+j+1 by omega] at jh
        rcases jh (hx.restrict u) (hy.restrict u) (by unfold m at r;omega) with p|p
        · exact .inl (p.mono u)
        rcases jh (hx.restrict v) (hy.restrict v) (by unfold m at s;omega) with q|q
        · exact .inl (q.mono v)
        exact .inr (Ladder.double u v w p q)
      · rcases ih (hx.restrict u) (hy.restrict u) (j+1) (by rw [← Nat.add_assoc]; unfold m at r;omega) with p|p
        · rcases ih (hx.restrict v) (hy.restrict v) (j+1) (by rw [← Nat.add_assoc]; unfold m at s;omega) with q|q
          · exact .inl (Ladder.double u v w p q)
          exact .inr (q.mono v)
        exact .inr (p.mono u)

#print axioms Ladder.double
#print axioms monotone_boxes
end
end OrchardAudit86.GP.Arc
