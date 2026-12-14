import Orchard.ArcRealShort

/-!
# Choosing the two endpoint pivots

All original smooth points between the extreme pivot angles are kept,
even when their rows are heavy. At each endpoint choose a pivot with
minimum loss among every point of the same label.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def arcFibre (U : Finset G) (ψ : G → ℝ) (a : G) := U.filter fun x => ψ x = ψ a

def arcInside (U : Finset G) (ψ : G → ℝ) (a b : G) :=
  U.filter fun x => ψ a ≤ ψ x ∧ ψ x ≤ ψ b

def arcExcess (w : OrchardFibre.Frame) (κ : G) (A : Finset G) (x : G) : ℤ :=
  max 0 (((missingRow κ A x).card : ℤ) - w.c)

def arcPrice (w : OrchardFibre.Frame) (κ : G) (A : Finset G) (a b : G) : ℤ :=
  max (arcExcess w κ A a) (arcExcess w κ A b)

/-- The retained set is U. The two endpoints a and b are also pivots. -/
structure ArcWindow (w : OrchardFibre.Frame) (κ : G) (A U : Finset G)
    (ψ : G → ℝ) (a b : G) : Prop where
  ready : w.Ready
  subset : U ⊆ A
  pivots : arcPivots w κ A ⊆ U
  outliers : (A \ U).card ≤ 1
  ternary : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ A, x+y = z+t → t ∈ U
  closed : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ A, x+y+z = κ → z ∈ U
  realized : ∃ (f : G → ℂ) (τ : ℂ),
    ArcLabel κ U (arcPivots w κ A) w.r f τ ∧ ψ = arcArg U f τ
  sine : ∀ x ∈ U, (w.r:ℝ) * sin (|ψ x|/2) ≤ 3 * (missingRow κ A x).card
  left : a ∈ arcPivots w κ A
  right : b ∈ arcPivots w κ A
  ordered : ψ a < ψ b
  short : ψ b - ψ a < π
  cover : arcPivots w κ A ⊆ arcInside U ψ a b
  first : ∀ x ∈ arcFibre U ψ a, (missingRow κ A a).card ≤ (missingRow κ A x).card
  last : ∀ x ∈ arcFibre U ψ b, (missingRow κ A b).card ≤ (missingRow κ A x).card

variable {w : OrchardFibre.Frame} {κ a b p x y : G} {A U : Finset G} {ψ : G → ℝ}
  {k : ℕ} {D : Finset (G × G)} {degree : G → ℤ}

omit [AddCommGroup G] [DecidableEq G] in
@[simp] theorem mem_arcFibre : x ∈ arcFibre U ψ a ↔ x ∈ U ∧ ψ x = ψ a := mem_filter

omit [AddCommGroup G] [DecidableEq G] in
@[simp] theorem mem_arcInside : x ∈ arcInside U ψ a b ↔ x ∈ U ∧ ψ a ≤ ψ x ∧ ψ x ≤ ψ b :=
  mem_filter

private theorem endpoint_min (ψ : G → ℝ) (hu : U ⊆ A) (hp : arcPivots w κ A ⊆ U)
    (hx : x ∈ arcPivots w κ A) :
    ∃ a ∈ arcPivots w κ A, ψ a = ψ x ∧
      ∀ y ∈ arcFibre U ψ a, (missingRow κ A a).card ≤ (missingRow κ A y).card := by
  have h₀ : x ∈ arcFibre U ψ x := mem_arcFibre.mpr ⟨hp hx,rfl⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image _ (fun z => (missingRow κ A z).card) ⟨x,h₀⟩
  obtain ⟨ha,he⟩ := mem_arcFibre.mp ha
  refine ⟨a,mem_filter.mpr ⟨hu ha, (Int.ofNat_le.mpr (hm _ h₀)).trans (mem_filter.mp hx).2⟩,
    he, ?_⟩
  intro y hy
  obtain ⟨hy,hh⟩ := mem_arcFibre.mp hy
  exact hm _ (mem_arcFibre.mpr ⟨hy, hh.trans he⟩)

theorem ArcBudget.window (h : ArcBudget w κ A k D degree) (hw : w.Ready)
    (hs : HasShortArc w κ A) : ∃ U ψ a b, ArcWindow w κ A U ψ a b := by
  obtain ⟨p,_,f,τ,hl,x,hx,y,hy,hxy,hshort,hcover⟩ := hs
  let H := arcGroup w κ A p
  let U := arcCore A H p
  let ψ := arcArg U f τ
  have hu : U ⊆ A := filter_subset _ _
  have hp : arcPivots w κ A ⊆ U := pivots_subset_arcCore w κ A p
  have hc := h.core_closed hw hp
  obtain ⟨a,ha,ha',hfirst⟩ := endpoint_min ψ hu hp hx
  obtain ⟨b,hb,hb',hlast⟩ := endpoint_min ψ hu hp hy
  refine ⟨U,ψ,a,b,hw,hu,hp,h.core_outside hw hp,?_,?_,⟨f,τ,hl,rfl⟩,?_,ha,hb,?_,?_,?_,hfirst,hlast⟩
  · intro x hx y hy z hz t ht he
    refine mem_arcCore.mpr ⟨ht,?_⟩
    rw [show t-p = (x-p)+(y-p)-(z-p) by
      rw [show (x-p)+(y-p) = x+y-(p+p) by abel,he]; abel]
    exact H.sub_mem (H.add_mem (mem_arcCore.mp hx).2 (mem_arcCore.mp hy).2) (mem_arcCore.mp hz).2
  · intro x hx y hy z hz he
    refine mem_arcCore.mpr ⟨hz,?_⟩
    rw [show z = κ-(x+y) by rw [← he]; abel]
    exact coset_completion hc (mem_arcCore.mp hx).2 (mem_arcCore.mp hy).2
  · intro x hx
    exact (hl.sine_bound hx).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast missingRow_core_le (A := A) hc (mem_arcCore.mp hx).2) (by norm_num))
  · rw [ha',hb']; exact hxy
  · rw [ha',hb']; exact hshort
  · intro z hz
    rw [mem_arcInside,ha',hb']
    exact ⟨hp hz,hcover z hz⟩

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b)
include h

theorem principal (x : G) : -π < ψ x ∧ ψ x ≤ π := by
  obtain ⟨f,τ,_,rfl⟩ := h.realized
  exact Complex.arg_mem_Ioc _

theorem abs_le (x : G) : |ψ x| ≤ π :=
  _root_.abs_le.mpr ⟨(h.principal x).1.le,(h.principal x).2⟩

theorem outside {x : G} (hx : x ∈ A \ arcInside U ψ a b) :
    w.b + 1 ≤ ((missingRow κ A x).card : ℤ) := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_contra! hb
  exact hn (h.cover (mem_filter.mpr ⟨hx,by omega⟩))

theorem price : 0 ≤ arcPrice w κ A a b ∧ arcPrice w κ A a b < w.d := by
  have := (mem_filter.mp h.left).2
  have := (mem_filter.mp h.right).2
  have := h.ready.2.2.1
  unfold arcPrice arcExcess OrchardFibre.Frame.d
  omega

theorem chosen :
    ∃ x ∈ arcInside U ψ a b, (x = a ∨ x = b) ∧ arcPrice w κ A a b = arcExcess w κ A x := by
  rcases max_choice (arcExcess w κ A a) (arcExcess w κ A b) with he | he
  · exact ⟨a,h.cover h.left,.inl rfl,he⟩
  · exact ⟨b,h.cover h.right,.inr rfl,he⟩

theorem losses :
    ((missingRow κ A a).card : ℤ) ≤ w.c + arcPrice w κ A a b ∧
    ((missingRow κ A b).card : ℤ) ≤ w.c + arcPrice w κ A a b := by
  have := h.price
  unfold arcPrice arcExcess at *
  omega

end ArcWindow
end Orchard

#print axioms Orchard.ArcBudget.window
#print axioms Orchard.ArcWindow.principal
#print axioms Orchard.ArcWindow.price
#print axioms Orchard.ArcWindow.chosen
#print axioms Orchard.ArcWindow.losses
