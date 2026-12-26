import research.phase86.PoleStep
import Mathlib.Tactic.LinearCombination

/-! Normalized real projective labels. A primal point [a:b:c] defines
the dual equation a*x+b*y+c=0 on the chart evaluating the common pole
O=[0:0:1] at 1. All original labels, including O if present, are allowed. -/
open Finset
namespace OrchardAudit86.APGeo
open PoleStep
open scoped Classical
noncomputable section

structure Label where
  a : ℝ
  b : ℝ
  c : ℝ

def Normal (l : Label) : Prop :=
  l.a = 1 ∨ (l.a = 0 ∧ l.b = 1) ∨ (l.a = 0 ∧ l.b = 0 ∧ l.c = 1)

def hits (l : Label) (x y : ℝ) := l.a*x + l.b*y + l.c = 0
def vert (x : ℝ) : Label := ⟨1,0,-x⟩
def horiz (y : ℝ) : Label := ⟨0,1,-y⟩
def diag (z : ℝ) : Label := ⟨1,1,-z⟩
def rev (z : ℝ) : Label := ⟨1,-1,-z⟩

def X (S : Finset Label) : Finset ℝ :=
  (S.filter fun l => l.a = 1 ∧ l.b = 0).image fun l => -l.c

def Y (S : Finset Label) : Finset ℝ :=
  (S.filter fun l => l.a = 0 ∧ l.b = 1).image fun l => -l.c

theorem mem_X {S : Finset Label} {x : ℝ} : x ∈ X S ↔ vert x ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,hl,rfl⟩ := mem_image.mp h
    obtain ⟨he,ha,hb⟩ := mem_filter.mp hl
    change a = 1 at ha
    change b = 0 at hb
    subst a b
    simpa [vert] using he
  · intro h
    exact mem_image.mpr ⟨vert x,mem_filter.mpr ⟨h,rfl,rfl⟩,neg_neg _⟩

theorem mem_Y {S : Finset Label} {y : ℝ} : y ∈ Y S ↔ horiz y ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,hl,rfl⟩ := mem_image.mp h
    obtain ⟨he,ha,hb⟩ := mem_filter.mp hl
    change a = 0 at ha
    change b = 1 at hb
    subst a b
    simpa [horiz] using he
  · intro h
    exact mem_image.mpr ⟨horiz y,mem_filter.mpr ⟨h,rfl,rfl⟩,neg_neg _⟩

theorem two_hits {l : Label} {x y u v b c : ℝ}
    (hn : Normal l) (h : hits l x y) (h' : hits l u v) (hne : y ≠ v)
    (e : x+b*y+c = 0) (e' : u+b*v+c = 0) : l = ⟨1,b,c⟩ := by
  rcases l with ⟨A,B,C⟩
  simp only [Normal,hits] at hn h h'
  have hA : A = 1 := by
    rcases hn with ha|⟨a,b'⟩|⟨a,b',c'⟩
    · exact ha
    · subst A B
      exact (hne (by linarith only [h,h'])).elim
    · subst A B C
      norm_num at h
  subst A
  have eq : (B-b)*(y-v) = 0 := by linear_combination h - h' - e + e'
  have hB := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hne))
  subst B
  have hC : C = c := by linarith only [h,e]
  subst C
  rfl

/-- Only the actual neighbor and three-line incidences of a receiving
unit patch are retained. No slope, step size or orientation is supplied. -/
structure Patch (S : Finset Label) (x y : ℝ) where
  xl : ℝ
  xr : ℝ
  yl : ℝ
  yr : ℝ
  nxl : Neighbors (X S) x xl
  nxr : Neighbors (X S) x xr
  nyl : Neighbors (Y S) y yl
  nyr : Neighbors (Y S) y yr
  dx : xl ≠ xr
  dy : yl ≠ yr
  center : Label
  lower : Label
  upper : Label
  m₀ : center ∈ S
  m₁ : lower ∈ S
  m₂ : upper ∈ S
  h₀ : hits center x y
  h₀' : hits center xr yl
  h₁ : hits lower xl y
  h₁' : hits lower x yl
  h₂ : hits upper xr y
  h₂' : hits upper x yr

/-- Canonical third-family germ with either orientation of its two neighbors. -/
def Germ {S : Finset Label} {x y : ℝ} (P : Patch S x y) : Prop :=
  P.center = diag (x+y) ∧
   ((P.lower = diag (x+y-1) ∧ P.upper = diag (x+y+1)) ∨
    (P.lower = diag (x+y+1) ∧ P.upper = diag (x+y-1)))

def UnitAt (U : Finset ℝ) (x : ℝ) := Neighbors U x (x-1) ∧ Neighbors U x (x+1)

theorem units {U : Finset ℝ} {x l r : ℝ} (h : UnitAt U x)
    (hl : Neighbors U x l) (hr : Neighbors U x r) (d : l ≠ r) :
    (l = x-1 ∧ r = x+1) ∨ (l = x+1 ∧ r = x-1) := by
  have hn : x-1 ≠ x+1 := by linarith
  rcases third_neighbor h.1 h.2 hn hl with h₁|h₁ <;>
    rcases third_neighbor h.1 h.2 hn hr with h₂|h₂ <;> simp_all


variable {S : Finset Label} {x y : ℝ}

theorem normal_step (P : Patch S x y) (norm : ∀ l ∈ S, Normal l)
    {u : ℝ} (hl : P.xl = x-u) (hr : P.xr = x+u)
    (kl : P.yl = y-u) (kr : P.yr = y+u) :
    P.center = diag (x+y) ∧ P.lower = diag (x+y-u) ∧ P.upper = diag (x+y+u) := by
  refine ⟨?_,?_,?_⟩ <;> unfold diag
  · exact two_hits (norm _ P.m₀) P.h₀ P.h₀' P.nyl.2.2.1 (by ring) (by linarith only [hr,kl])
  · exact two_hits (norm _ P.m₁) P.h₁ P.h₁' P.nyl.2.2.1
      (by linarith only [hl]) (by linarith only [kl])
  · exact two_hits (norm _ P.m₂) P.h₂ P.h₂' P.nyr.2.2.1
      (by linarith only [hr]) (by linarith only [kr])

theorem patch_dichotomy (P : Patch S x y) (norm : ∀ l ∈ S, Normal l)
    (hx : UnitAt (X S) x) (hy : UnitAt (Y S) y) :
    Germ P ∨ P.center = rev (x-y) := by
  rcases units hx P.nxl P.nxr P.dx with ⟨xl,xr⟩|⟨xl,xr⟩ <;>
    rcases units hy P.nyl P.nyr P.dy with ⟨yl,yr⟩|⟨yl,yr⟩
  · obtain ⟨h,h₁,h₂⟩ := normal_step P norm xl xr yl yr
    exact .inl ⟨h,.inl ⟨h₁,h₂⟩⟩
  · right
    unfold rev
    exact two_hits (norm _ P.m₀) P.h₀ P.h₀' P.nyl.2.2.1 (by ring) (by linarith only [xr,yl])
  · right
    unfold rev
    exact two_hits (norm _ P.m₀) P.h₀ P.h₀' P.nyl.2.2.1 (by ring) (by linarith only [xr,yl])
  · obtain ⟨h,h₁,h₂⟩ := normal_step (u := -1) P norm
      (by linarith only [xl]) (by linarith only [xr]) (by linarith only [yl]) (by linarith only [yr])
    left
    exact ⟨h,.inr ⟨by simpa using h₁,by simpa only [sub_eq_add_neg] using h₂⟩⟩

def Exact (S : Finset Label) (x y : ℝ) : Prop :=
  ∀ l ∈ S, hits l x y ↔ l = vert x ∨ l = horiz y ∨ l = diag (x+y)

theorem fourth_impossible {u v : ℝ} (he : Exact S u v) (hc : rev (x-y) ∈ S) :
    u-v ≠ x-y := by
  intro h
  have hh : hits (rev (x-y)) u v := by unfold hits rev; dsimp; linarith
  rcases (he _ hc).mp hh with e|e|e
  · have eq := congrArg Label.b e
    norm_num [rev,vert] at eq
  · have eq := congrArg Label.a e
    norm_num [rev,horiz] at eq
  · have eq := congrArg Label.b e
    norm_num [rev,diag] at eq

#print axioms normal_step
#print axioms patch_dichotomy
#print axioms fourth_impossible
#print axioms mem_X
#print axioms mem_Y
#print axioms two_hits
#print axioms units
end
end OrchardAudit86.APGeo
