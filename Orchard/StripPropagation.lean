import Orchard.StripHexagon
import Orchard.StripInterpolation

/-!
# Propagating one cubic along the run

The initial outer row and two fixed first rows give a seed of nine
points. The cubic is chosen exactly once. At every subsequent window
its own outer point is first recovered from the old prefix. Thus a
change of side does not require a second equation or a uniqueness
claim for reducible cubics.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows.Run
open OrchardPlane (Form)

variable {S : Finset Point} {p w : Point} {F : Form ℝ} {d : Run} {i k : ℕ}

structure Prefix (d : Run) (p : Point) (F : Form ℝ) (k : ℕ) : Prop where
  pivot : ZeroAt F p
  up : ZeroAt F d.u
  down : ZeroAt F d.v
  left : ∀ i, i < k → ZeroAt F (d.q i)
  right : ∀ i, i < k → ZeroAt F (d.r i)

theorem Prefix.flip (h : d.Prefix p F k) : d.flip.Prefix p F k :=
  ⟨h.pivot,h.down,h.up,h.right,h.left⟩

theorem Prefix.supports (h : d.Prefix p F d.m) (hf : F.full) : Supports p d.partners F := by
  refine ⟨hf,h.pivot,?_⟩
  intro x hx
  rcases partners_cases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact h.left i hi
  · exact h.right i hi

namespace Valid

variable (h : d.Valid S p)
include h

theorem middle (i : ℕ) (hi : i+2 < d.m) :
    Hexagon S d.v p d.u (d.q i) (d.q (i+1)) (d.q (i+2))
      (d.r i) (d.r (i+1)) (d.r (i+2)) where
  dn := ⟨h.q_ne (by omega) (by omega) (by omega),h.q_ne (by omega) hi (by omega),
    h.q_ne (by omega) hi (by omega)⟩
  center := h.central (i+1) (by omega)
  row₁ := (h.minus i (by omega)).swap_last
  row₂ := h.central (i+2) hi
  row₃ := h.plus i (by omega)
  col₁ := (h.minus (i+1) hi).swap_last
  col₂ := h.central i (by omega)
  col₃ := h.plus (i+1) hi

theorem shifted (i : ℕ) (hi : i+3 < d.m) (h₀ : Regular S w (d.q (i+2)) (d.r i))
    (h₁ : Regular S w (d.q (i+3)) (d.r (i+1))) :
    Hexagon S p d.u w (d.q (i+1)) (d.q (i+2)) (d.q (i+3))
      (d.r i) (d.r (i+1)) (d.r (i+2)) where
  dn := ⟨h.q_ne (by omega) (by omega) (by omega),h.q_ne (by omega) hi (by omega),
    h.q_ne (by omega) hi (by omega)⟩
  center := h.plus (i+1) (by omega)
  row₁ := h.central (i+1) (by omega)
  row₂ := h.plus (i+2) hi
  row₃ := h₀
  col₁ := h.central (i+2) (by omega)
  col₂ := h.plus i (by omega)
  col₃ := h₁

theorem seed (hw : OuterAt S d.q d.r 0 w) :
    ∃ F : Form ℝ, F.full ∧ d.Prefix p F 4 ∧ ZeroAt F w := by
  let A := [p,d.u,d.v,w,d.q 0,d.q 1,d.q 2,d.r 0,d.r 1].toFinset
  have hc : A.card ≤ 9 := List.toFinset_card_le _
  have hq (Q : Quad) (hn : Q.Nonzero) (ha : ∀ x ∈ A, Q.On x) : False :=
    h.no_quad Q hn (ha _ (by simp [A])) (ha _ (by simp [A])) (ha _ (by simp [A]))
      (ha _ (by simp [A])) (ha _ (by simp [A])) (ha _ (by simp [A]))
  obtain ⟨F,hf,hz⟩ := interpolate hc hq
  have hp : ZeroAt F p := hz _ (by simp [A])
  have hu : ZeroAt F d.u := hz _ (by simp [A])
  have hv : ZeroAt F d.v := hz _ (by simp [A])
  have hw' : ZeroAt F w := hz _ (by simp [A])
  have hq₀ : ZeroAt F (d.q 0) := hz _ (by simp [A])
  have hq₁ : ZeroAt F (d.q 1) := hz _ (by simp [A])
  have hq₂ : ZeroAt F (d.q 2) := hz _ (by simp [A])
  have hr₀ : ZeroAt F (d.r 0) := hz _ (by simp [A])
  have hr₁ : ZeroAt F (d.r 1) := hz _ (by simp [A])
  have hn := h.five
  have hr₂ := (h.middle 0 (by omega)).add_r hv hp hu hq₀ hq₁ hq₂ hr₀ hr₁
  have hq₃ := (h.shifted 0 (by omega) hw.1 hw.2.1).add_q hp hu hw' hq₁ hq₂ hr₀ hr₁ hr₂
  have hr₃ := (h.middle 1 (by omega)).add_r hv hp hu hq₁ hq₂ hq₃ hr₁ hr₂
  refine ⟨F,hf,⟨hp,hu,hv,?_,?_⟩,hw'⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [hq₀,hq₁,hq₂,hq₃]
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [hr₀,hr₁,hr₂,hr₃]

theorem positive_step (hi : i+4 < d.m) (hw : Outer S d.q d.r i)
    (hz : d.Prefix p F (i+4)) : d.Prefix p F (i+5) := by
  obtain ⟨w,h₀,h₁,h₂⟩ := hw
  have hw' := (h.shifted i (by omega) h₀ h₁).add_p hz.pivot hz.up
    (hz.left _ (by omega)) (hz.left _ (by omega)) (hz.left _ (by omega))
    (hz.right _ (by omega)) (hz.right _ (by omega)) (hz.right _ (by omega))
  have hq := (h.shifted (i+1) hi h₁ h₂).add_q hz.pivot hz.up hw'
    (hz.left _ (by omega)) (hz.left _ (by omega)) (hz.right _ (by omega))
    (hz.right _ (by omega)) (hz.right _ (by omega))
  have hr := (h.middle (i+2) hi).add_r hz.down hz.pivot hz.up
    (hz.left _ (by omega)) (hz.left _ (by omega)) hq
    (hz.right _ (by omega)) (hz.right _ (by omega))
  refine ⟨hz.pivot,hz.up,hz.down,?_,?_⟩
  · intro j hj
    by_cases he : j = i+4
    · subst j
      exact hq
    · exact hz.left j (by omega)
  · intro j hj
    by_cases he : j = i+4
    · subst j
      exact hr
    · exact hz.right j (by omega)

theorem step (hi : i+4 < d.m) (hz : d.Prefix p F (i+4)) : d.Prefix p F (i+5) := by
  rcases h.outer i hi with hpos | hneg
  · exact h.positive_step hi hpos hz
  · exact (h.flip.positive_step hi hneg hz.flip).flip

theorem propagate (hz : d.Prefix p F 4) : d.Prefix p F d.m := by
  have h₀ : ∀ i, i+4 ≤ d.m → d.Prefix p F (i+4) := by
    intro i
    induction i with
    | zero => exact fun _ => hz
    | succ i ih => exact fun hi => h.step (by omega) (ih (by omega))
  have hn := h.five
  have he := h₀ (d.m-4) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ d.m)] at he

theorem single_equation (hw : OuterAt S d.q d.r 0 w) :
    ∃ F : Form ℝ, Supports p d.partners F ∧ ZeroAt F d.u ∧ ZeroAt F d.v ∧ ZeroAt F w := by
  obtain ⟨F,hf,hz,hw'⟩ := h.seed hw
  exact ⟨F,(h.propagate hz).supports hf,hz.up,hz.down,hw'⟩

end Valid
end Orchard.RealRows.Run

#print axioms Orchard.RealRows.Run.Valid.seed
#print axioms Orchard.RealRows.Run.Valid.positive_step
#print axioms Orchard.RealRows.Run.Valid.propagate
#print axioms Orchard.RealRows.Run.Valid.single_equation
