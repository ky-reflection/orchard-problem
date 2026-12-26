import research.phase86.AnchorTraceBound
import research.phase86.PoleStepAngles

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point} {n : ℕ}

/-- Read the support of the partner from a measured hexagon.
Only the three local labels at indices -1,0,1 are needed here. -/
def Recorded (S : Finset Point) (V₀ : Finset (Set Point)) (A : Point → Point → Set Point)
    (n : ℕ) : Prop :=
  ∀ p q r, Regular S p q r → line p q ∈ V₀ →
    ∃ H : Hex S n, H.P 0 = p ∧ H.Q 0 = q ∧ H.R 0 = r ∧
    IsLine (A p q) ∧ ∀ i, Within n i → H.Q i ∈ A p q

theorem hex_center (H : Hex S n) {i : ℤ} (hi : Within n i) :
    Regular S (H.P 0) (H.Q i) (H.R i) := by
  simpa only [zero_add] using H.cell (Weave.zero _) hi (by simpa using hi)

theorem hex_ne (cut : Cut S τ) (H : Hex S n)
    {i j : ℤ} (hi : Within n i) (hj : Within n j) (ne : i ≠ j) :
    slope τ (H.P 0) (H.Q i) ≠ slope τ (H.P 0) (H.Q j) := by
  intro eq
  have a := hex_center H hi
  have b := hex_center H hj
  have h := (point_line cut a.p_mem (mem_erase.mpr ⟨a.pq.symm,a.q_mem⟩)
      (mem_erase.mpr ⟨b.pq.symm,b.q_mem⟩)).mp eq
  have m : H.Q j ∈ line (H.P 0) (H.Q i) := h.symm ▸ right_mem_line _ _
  rcases APGeo.exact_three a.p_mem a.q_mem a.r_mem a.pq a.pr a.qr
    (mem_tripleLines.mpr ⟨a.isLine,a.card⟩) a.col b.q_mem m with he|he|he
  · exact b.pq he.symm
  · exact H.qn hi hj ne he.symm
  exact H.qnr hj hi he

theorem hex_trace (cut : Cut S τ) (sp : Spans S) (hn : 1 ≤ n)
    (rec : Recorded S V₀ A n) : Traced S V₀ τ A := by
  intro p q r reg hv
  obtain ⟨H,rfl,rfl,rfl,l,h⟩ := rec p q r reg hv
  have hm : Within n (-1) := by omega
  have hp : Within n 1 := by omega
  have a := H.faces (Weave.zero _) hm (by omega) (by omega) (by omega)
  have b := H.faces (Weave.zero _) (Weave.zero _) (by omega) (by omega) (by omega)
  have lg := H.p_gap cut sp hm (by omega)
  have rg := H.p_gap cut sp (Weave.zero _) (by omega)
  norm_num at a b lg rg
  obtain ⟨wm,fm⟩ := a.2
  obtain ⟨wp,fp⟩ := b.1
  exact ⟨l,h _ (Weave.zero _), H.Q (-1), H.R (-1), H.Q 1, H.R 1,
    ⟨hex_center H hm,⟨wm,fm.swap⟩,a.1,lg.symm,h _ hm⟩,
    ⟨hex_center H hp,⟨wp,fp.swap⟩,b.2,rg,h _ hp⟩,
    H.qn hm hp (by decide),hex_ne cut H hm hp (by decide)⟩

theorem recorded_bound (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V₀ ⊆ tripleLines S) (sp : Spans S)
    (hn : 1 ≤ n) (hex : Recorded S V₀ A n)
    (localData : ∀ l ∈ D, AtLine S V₀ τ A l) (sub : D ⊆ V₀) :
    D.card ≤ price h * (2*defects S + 6*(tripleLines S \ V₀).card) :=
  trace_bound D h large cut good sp (hex_trace cut sp hn hex) localData sub

#print axioms hex_center
#print axioms hex_ne
#print axioms hex_trace
#print axioms recorded_bound

end
end OrchardAudit86.Anchor
