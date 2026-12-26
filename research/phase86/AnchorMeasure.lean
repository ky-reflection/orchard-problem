import research.phase86.AnchorHex
import research.phase86.PoleStepAxes

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point} {n : ℕ}

def Measured (S : Finset Point) (V₀ : Finset (Set Point)) (A : Point → Point → Set Point)
    (n : ℕ) : Prop :=
  ∀ p q r, Regular S p q r → line p q ∈ V₀ →
    ∃ (H : Hex S n) (D : Axes H), H.P 0 = p ∧ H.Q 0 = q ∧ H.R 0 = r ∧
      A q p = D.X ∧ A p q = D.Y ∧ A p r = D.Z

def Ordered (S : Finset Point) (V₀ : Finset (Set Point)) (n : ℕ) : Prop :=
  ∀ p q r, Regular S p q r → line p q ∈ V₀ →
    ∃ H : Hex S n, H.P 0 = p ∧ H.Q 0 = q ∧ H.R 0 = r ∧ Nonempty (Axes H)

theorem measured_trace (m : Measured S V₀ A n) : Recorded S V₀ A n := by
  intro p q r reg h
  obtain ⟨H,D,hp,hq,hr,_,e,_⟩ := m p q r reg h
  rw [e]
  exact ⟨H,hp,hq,hr,D.lineY,D.qy⟩

def BaseAxis (S : Finset Point) (p q r : Point) (L : Set Point) :=
  IsLine L ∧ q ∈ L ∧ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ IsBase S p r a ∧ IsBase S p r b

theorem base_unique (sp : Spans S) (reg : Regular S p q r)
    {L M : Set Point} (a : BaseAxis S p q r L) (b : BaseAxis S p q r M) : L = M := by
  obtain ⟨hl,_,x,mx,y,my,ne,hx,hy⟩ := a
  obtain ⟨hm,_,i,mi,j,mj,n,hi,hj⟩ := b
  have move (z : Point) (hz : IsBase S p r z) : z ∈ M := by
    rcases IsBase.pair sp reg.swap_last hi hj n hz with rfl|rfl <;> assumption
  exact (line_unique hl mx my ne).trans (line_unique hm (move _ hx) (move _ hy) ne).symm

theorem base_read (H : Hex S n) (D : Axes H) (hn : 1 ≤ n) :
    BaseAxis S (H.Q 0) (H.P 0) (H.R 0) D.X ∧
    BaseAxis S (H.P 0) (H.Q 0) (H.R 0) D.Y ∧
    BaseAxis S (H.P 0) (H.R 0) (H.Q 0) D.Z := by
  have hm : Within n (-1) := by omega
  have hp : Within n 1 := by omega
  have a := H.faces (Weave.zero _) hm (by omega) (by omega) (by omega)
  have b := H.faces (Weave.zero _) (Weave.zero _) (by omega) (by omega) (by omega)
  have c := H.faces hm (Weave.zero _) (by omega) (by omega) (by omega)
  have d := H.faces hp hm (by omega) (by omega) (by omega)
  norm_num at a b c d
  obtain ⟨wa,fa⟩ := a.2
  obtain ⟨wb,fb⟩ := b.1
  obtain ⟨wc,fc⟩ := c.2
  obtain ⟨wd,fd⟩ := d.1
  exact ⟨⟨D.lineX,D.px _ (Weave.zero _),_,D.px _ hm,_,D.px _ hp,H.pn hm hp (by decide),
    ⟨wc,fc.cycle⟩,⟨wd,fd.cycle⟩⟩,
    ⟨D.lineY,D.qy _ (Weave.zero _),_,D.qy _ hm,_,D.qy _ hp,H.qn hm hp (by decide),
      ⟨wa,fa.swap⟩,⟨wb,fb.swap⟩⟩,
    ⟨D.lineZ,D.rz _ (Weave.zero _),_,D.rz _ hm,_,D.rz _ hp,H.rn hm hp (by decide),a.1,b.2⟩⟩

theorem assign_axes (sp : Spans S) (hn : 1 ≤ n) (data : Ordered S V₀ n) :
    ∃ A, Measured S V₀ A n := by
  have ex (p q : Point) : ∃ L : Set Point,
      ∀ r, Regular S p q r → BaseAxis S p q r L ∨ ¬∃ M, BaseAxis S p q r M := by
    by_cases h : ∃ r, Regular S p q r ∧ ∃ M, BaseAxis S p q r M
    · obtain ⟨r,hr,L,hl⟩ := h
      exact ⟨L,fun t ht => .inl ((hr.unique ht) ▸ hl)⟩
    exact ⟨∅,fun t ht => .inr (fun e => h ⟨t,ht,e⟩)⟩
  choose B hb using ex
  have key (p q r : Point) (hr : Regular S p q r) (L : Set Point)
      (hl : BaseAxis S p q r L) : B p q = L := by
    rcases hb p q r hr with h|h
    · exact base_unique sp hr h hl
    exact (h ⟨L,hl⟩).elim
  refine ⟨B,?_⟩
  intro p q r hr mem
  obtain ⟨H,rfl,rfl,rfl,⟨D⟩⟩ := data p q r hr mem
  obtain ⟨x,y,z⟩ := base_read H D hn
  exact ⟨H,D,rfl,rfl,rfl,key _ _ _ hr.swap _ x,key _ _ _ hr _ y,key _ _ _ hr.swap_last _ z⟩

#print axioms measured_trace
#print axioms base_unique
#print axioms base_read
#print axioms assign_axes
end
end OrchardAudit86.Anchor
