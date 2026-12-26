import research.phase86.APGeoGaugeCycle
import research.phase86.PoleStepTriples
/-! A cyclic atlas exists for every actual AP patch, including the case
when the original common point is at infinity. The only projective input
is collinearity of the three dual axis points. -/
open Finset Orchard Orchard.RealRows
namespace OrchardAudit86
open Anchor APGeo Weave
open scoped Classical
noncomputable section
variable {S : Finset Point} {τ : ℝ}

namespace Cal
def side (τ : ℝ) (z : Point) (s : ℝ) : Row :=
  (s*z.1, s*(1+τ*z.1), -s*z.2)

theorem side_value (τ : ℝ) (z : Point) (s : ℝ) (p : Point) :
    ev (side τ z s) p = s*((p.1+τ*p.2)*z.1+p.2-z.2) := by
  simp only [side,ev]
  ring

theorem side_zero (τ : ℝ) (z : Point) {s : ℝ} (hs : s ≠ 0) (p : Point) :
    p ∈ dual τ z ↔ ev (side τ z s) p = 0 := by
  rw [side_value,mul_eq_zero]
  simp [hs,dual,sub_eq_zero]

theorem mixed_rows {X Y Z : Point} (hxy : X ≠ Y) (hyz : Y ≠ Z) (hzx : Z ≠ X)
    (con : Collinear X Y Z) (τ : ℝ) :
    ∃ a b : Row, (∀ p, p ∈ dual τ X ↔ ev b p = 0) ∧
      (∀ p, p ∈ dual τ Y ↔ ev a p = 0) ∧
      (∀ p, p ∈ dual τ Z ↔ ev a p = ev b p) := by
  obtain ⟨t,rfl⟩ := exists_param hxy (show Z ∈ line X Y from con)
  have ht : t ≠ 0 := by intro he; simp [he] at hzx
  have ht' : t-1 ≠ 0 := by intro he; simp [sub_eq_zero.mp he] at hyz
  refine ⟨side τ Y t,side τ X (t-1),side_zero τ X ht',side_zero τ Y ht,?_⟩
  intro p
  rw [side_zero τ _ one_ne_zero,side_value,side_value,side_value]
  unfold along
  dsimp only
  constructor <;> intro h <;> linear_combination h

theorem normalize_axis (G : Tiny S) {a : Row}  :
    ∃ c : Row, ev c (G.P 0) = 0 ∧ ev c (G.Q 0) = 0 ∧
      ev c (G.P 1) = -ev a (G.P 1) := by
  let w := Orchard.Dual.cross (G.P 0) (G.Q 0)
  have h : Orchard.Dual.val (G.P 1) w ≠ 0 := by
    intro h
    have he := (G.reg.mem_iff (tiny_P G (i := 1) (by decide))).mp
      (Orchard.Dual.cross_zero.mp h)
    rcases he with e|e|e
    · exact G.pn (by decide) (by decide) (by decide) e
    · exact G.pq (by decide) (by decide) e
    · exact G.rp (by decide) (by decide) e.symm
  let t := -ev a (G.P 1)/Orchard.Dual.val (G.P 1) w
  let c : Row := (t*w.x,t*w.y,t*w.z)
  have e (p : Point) : ev c p = t*Orchard.Dual.val p w := by
    simp only [ev,c,Orchard.Dual.val]
    ring
  have p : Orchard.Dual.val (G.P 0) w = 0 :=
    Orchard.Dual.cross_zero.mpr (left_mem_line _ _)
  have q : Orchard.Dual.val (G.Q 0) w = 0 :=
    Orchard.Dual.cross_zero.mpr (right_mem_line _ _)
  refine ⟨c,by rw [e,p,mul_zero],by rw [e,q,mul_zero],?_⟩
  rw [e]
  exact div_mul_cancel₀ _ h

#print axioms side_value
#print axioms side_zero
#print axioms mixed_rows
#print axioms normalize_axis
end Cal

namespace Anchor
open Cal
theorem calibration (cut : Cut S τ) (G : Tiny S)
    (con : Collinear (address τ G.axisP) (address τ G.axisQ) (address τ G.axisR)) :
    ∃ E : Atlas S, Calibrated G E := by
  have ne := G.axes.distinct
  have hxy : address τ G.axisP ≠ address τ G.axisQ :=
    fun e => ne.1 (address_inj cut G.p_axis G.q_axis e)
  have hyz : address τ G.axisQ ≠ address τ G.axisR :=
    fun e => ne.2.1 (address_inj cut G.q_axis G.r_axis e)
  have hzx : address τ G.axisR ≠ address τ G.axisP :=
    fun e => ne.2.2 (address_inj cut G.r_axis G.p_axis e)
  obtain ⟨a,b,px,qy,rz⟩ := mixed_rows hxy hyz hzx con τ
  rw [← dual_address cut G.p_axis] at px
  rw [← dual_address cut G.q_axis] at qy
  rw [← dual_address cut G.r_axis] at rz
  have ap : ev a (G.P 0) ≠ 0 := mt (qy _).mpr (G.axes.p_off (i := 0) (by decide)).1
  have bp := (px _).mp (G.p.2.2 0 (by decide))
  have aq := (qy _).mp (G.q.2.2 0 (by decide))
  have bq : ev b (G.Q 0) ≠ 0 := mt (px _).mpr (G.axes.q_off (i := 0) (by decide)).1
  have au : ev a (G.P 1) ≠ 0 := mt (qy _).mpr (G.axes.p_off (i := 1) (by decide)).1
  have bu := (px _).mp (G.p.2.2 1 (by decide))
  obtain ⟨c,cp,cq,cu⟩ := normalize_axis G (a := a)
  have cu' : ev c (G.P 1) ≠ 0 := by rw [cu]; exact neg_ne_zero.mpr au
  let D : Data S := ⟨a,b,c,det_nonzero ap bp cp aq bq cq cu',
    G.axisP,G.axisQ,G.axisR,G.p.1,G.q.1,G.r.1,px,qy,rz⟩
  refine ⟨D.atlas,rfl,rfl,rfl,(D.xform _ _).mpr ⟨ap,bp,?_⟩,
    (D.yform _ _).mpr ⟨aq,bq,?_⟩,(D.xform _ _).mpr ⟨au,bu,?_⟩⟩
  · simpa [D] using cp
  · simpa [D] using cq
  · simpa [D] using cu

#print axioms calibration
end Anchor
end
end OrchardAudit86
