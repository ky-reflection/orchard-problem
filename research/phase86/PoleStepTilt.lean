import research.phase86.PoleStepRotate
import research.phase86.PoleStepAngles
import research.phase86.PoleStepGrids

/-! A common affine chart for all GP centers and their supports.
Start with X=x+τy, then use (X,y)/(1+εX). This is a projectivity,
not merely an affine shear. In the dual plane (t,z) becomes (t+εz,z). -/
open Orchard Finset
namespace OrchardAudit86.Weave
open Anchor PoleStep
open scoped Classical
noncomputable section

def abscissa (τ : ℝ) (p : Point) := p.1+τ*p.2
def dual (τ : ℝ) (z : Point) : Set Point := {p | (p.1+τ*p.2)*z.1+p.2=z.2}

def address (τ : ℝ) (L : Set Point) : Point :=
  if h : ∃ z : Point, L = dual τ z then h.choose else 0

def tilt (ε : ℝ) (z : Point) : Point := (z.1+ε*z.2,z.2)

variable {S : Finset Point} {τ : ℝ} {L : Set Point}

theorem x_inj (cut : Cut S τ) : Set.InjOn (abscissa τ) ↑S := by
  intro p hp q hq he
  by_contra hn
  apply cut p hp q hq hn
  unfold abscissa at he
  unfold offset
  linear_combination -he

theorem dual_of_axis (cut : Cut S τ) (line : IsLine L) (rich : 2 ≤ (pointsOn S L).card) :
    ∃ z, L = dual τ z := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp rich
  obtain ⟨hp,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hql⟩ := mem_pointsOn.mp hq
  let t := (p.2-q.2)/(abscissa τ q-abscissa τ p)
  have e : t*(abscissa τ q-abscissa τ p) = p.2-q.2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => ne (x_inj cut hp hq h.symm))
  let z := abscissa τ p*t+p.2
  refine ⟨(t,z),?_⟩
  have nl : t ≠ 0 ∨ 1+τ*t ≠ 0 := by
    by_cases he : t = 0
    · right; simp [he]
    exact .inl he
  have pl : p ∈ linearLine t (1+τ*t) z := by
    rw [mem_linearLine]
    unfold z abscissa
    ring
  have ql : q ∈ linearLine t (1+τ*t) z := by
    rw [mem_linearLine]
    unfold z
    unfold abscissa at e ⊢
    linear_combination e
  rw [line_unique line hpl hql ne,← linearLine_eq nl pl ql ne]
  ext r
  change t*r.1+(1+τ*t)*r.2=z ↔ (r.1+τ*r.2)*t+r.2=z
  constructor <;> intro h <;> linear_combination h

theorem dual_address (cut : Cut S τ) (h : L ∈ lines S) :
    L = dual τ (address τ L) := by
  have ex := dual_of_axis cut (mem_lines.mp h).1 (mem_lines.mp h).2
  rw [address,dite_eq_left ex]
  exact ex.choose_spec

theorem address_inj (cut : Cut S τ) : Set.InjOn (address τ) ↑(lines S) := by
  intro J hJ K hK e
  exact (dual_address cut hJ).trans ((congrArg (dual τ) e).trans (dual_address cut hK).symm)

theorem tilt_collinear (ε : ℝ) (p q r : Point) :
    Collinear (tilt ε p) (tilt ε q) (tilt ε r) ↔ Collinear p q r := by
  simp only [Collinear,tilt]
  constructor <;> intro h <;> linear_combination h

def scale (τ ε : ℝ) (p : Point) := 1+ε*abscissa τ p

structure Tilted (S : Finset Point) (τ ε : ℝ) : Prop where
  cut : Cut S τ
  finite : ∀ p ∈ S, scale τ ε p ≠ 0
  distinct : Set.InjOn (fun L => (tilt ε (address τ L)).1) ↑(lines S)

theorem tilt_exists (cut : Cut S τ) : ∃ ε : ℝ, Tilted S τ ε := by
  let badp := S.image fun p => -1 / abscissa τ p
  let badl := (lines S).offDiag.image fun e =>
    ((address τ e.1).1 - (address τ e.2).1) / ((address τ e.2).2 - (address τ e.1).2)
  obtain ⟨ε,h⟩ := Infinite.exists_notMem_finset (badp ∪ badl)
  refine ⟨ε, cut, ?_, ?_⟩
  · intro p hp he
    apply h
    apply mem_union_left
    apply mem_image.mpr
    have ne : abscissa τ p ≠ 0 := by
      intro e
      simp [scale,e] at he
    exact ⟨p,hp,(div_eq_iff ne).mpr (by unfold scale at he; linarith)⟩
  · intro J hJ K hK he
    by_contra ne
    simp only [tilt] at he
    have nd : (address τ K).2 - (address τ J).2 ≠ 0 := by
      intro e
      have h₂ := sub_eq_zero.mp e
      rw [h₂] at he
      exact ne (address_inj cut hJ hK (Prod.ext (by linarith) h₂.symm))
    exact h (mem_union_right _ (mem_image.mpr ⟨(J,K),mem_offDiag.mpr ⟨hJ,hK,ne⟩,
      (div_eq_iff nd).mpr (by dsimp; linarith)⟩))

variable {ε : ℝ}

namespace Tilted
variable (H : Tilted S τ ε)

def m (τ ε : ℝ) (p : Point) := abscissa τ p / scale τ ε p
def b (τ ε : ℝ) (p : Point) := p.2 / scale τ ε p

include H in
theorem inject : Set.InjOn (m τ ε) ↑S := by
  intro p hp q hq he
  unfold m at he
  rw [div_eq_div_iff (H.finite p hp) (H.finite q hq)] at he
  apply x_inj H.cut hp hq
  unfold scale at he
  linear_combination he

def sweep : Sweep.Lines Point where
  labels := S
  m := m τ ε
  b := b τ ε
  separate _ hp _ hq h _ := H.inject hp hq h

def loc (τ ε : ℝ) (L : Set Point) := tilt ε (address τ L)

theorem hits (hl : L ∈ lines S) :
    H.sweep.hits (loc τ ε L).1 (loc τ ε L).2 = pointsOn S L := by
  ext p
  rw [Sweep.Lines.hits,mem_filter,mem_pointsOn]
  refine and_congr_right fun hp => ?_
  have hn := H.finite p hp
  have he : p ∈ L ↔ abscissa τ p*(address τ L).1+p.2=(address τ L).2 :=
    show p ∈ L ↔ p ∈ dual τ (address τ L) from Set.ext_iff.mp (dual_address H.cut hl) p
  rw [he]
  simp only [Sweep.Lines.y,sweep,m,b,loc,tilt]
  field_simp
  unfold scale
  constructor <;> intro e <;> linear_combination e

end Tilted
#print axioms x_inj
#print axioms dual_of_axis
#print axioms dual_address
#print axioms address_inj
#print axioms tilt_collinear
#print axioms tilt_exists
#print axioms Tilted.inject
#print axioms Tilted.sweep
#print axioms Tilted.hits
end
end OrchardAudit86.Weave
