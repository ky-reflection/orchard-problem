import research.phase86.InverseGap
import research.phase86.GPPhysical

noncomputable section
namespace OrchardAudit86.Sweep.Lines
open Finset Orchard GP PoleStep
open scoped Classical
variable {A : Type} (s : Lines A)

def angle (q r : A) := (s.b q - s.b r)/(s.m r - s.m q)
def height (p r : A) := (s.m r - s.m p)⁻¹
def allAngles (q : A) := (s.labels.erase q).image (s.angle q)
def fiber (p : A) (u : Point) := (s.hits u.1 u.2).erase p
def spread (p : A) (r l : A) := |s.height p r - s.height p l|

theorem through {p r : A} {u : Point} (hp : p ∈ s.hits u.1 u.2)
    (hr : r ∈ s.fiber p u) :
    s.m r ≠ s.m p ∧ s.b r - s.b p = (s.m p - s.m r)*u.1 ∧ s.angle p r = u.1 := by
  obtain ⟨ne,hr⟩ := mem_erase.mp hr
  obtain ⟨mp,ep⟩ := mem_filter.mp hp
  obtain ⟨mr,er⟩ := mem_filter.mp hr
  unfold y at ep er
  have h : s.m r ≠ s.m p := by
    intro e
    rw [e] at er
    exact ne (s.separate _ mr _ mp e (by linarith))
  refine ⟨h,by nlinarith,?_⟩
  unfold angle
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  nlinarith

theorem inverse {p q r : A} {u x : Point}
    (px : p ∈ s.hits x.1 x.2) (qx : q ∈ s.fiber p x)
    (pu : p ∈ s.hits u.1 u.2) (ru : r ∈ s.fiber p u)
    (ne : u.1 ≠ x.1) (sep : s.m r ≠ s.m q) :
    s.angle q r ≠ x.1 ∧
    (s.height p r - s.height p q) * (s.m q - s.m p) = - invAt x.1 (s.angle q r)*(u.1-x.1) := by
  obtain ⟨a,e,_⟩ := s.through px qx
  obtain ⟨b,f,_⟩ := s.through pu ru
  have eq : (s.angle q r - x.1)*(s.m r - s.m q) = (s.m r - s.m p)*(u.1-x.1) := by
    rw [sub_mul,angle,div_mul_cancel₀ _ (sub_ne_zero.mpr sep)]
    linear_combination e - f
  have h : s.angle q r - x.1 ≠ 0 := by
    intro z
    rw [z,zero_mul] at eq
    exact mul_ne_zero (sub_ne_zero.mpr b) (sub_ne_zero.mpr ne) eq.symm
  refine ⟨sub_ne_zero.mp h,?_⟩
  have hq := sub_ne_zero.mpr a
  have hr := sub_ne_zero.mpr b
  unfold invAt height
  field_simp
  linear_combination -eq

theorem distance {p q r l : A} {u x : Point}
    (px : p ∈ s.hits x.1 x.2) (qx : q ∈ s.fiber p x)
    (pu : p ∈ s.hits u.1 u.2) (ru : r ∈ s.fiber p u) (lu : l ∈ s.fiber p u)
    (ne : u.1 ≠ x.1) (sr : s.m r ≠ s.m q) (sl : s.m l ≠ s.m q) :
    |s.height p r - s.height p l| * |s.m q - s.m p| =
      |invAt x.1 (s.angle q r) - invAt x.1 (s.angle q l)| * |u.1 - x.1| := by
  have e := (s.inverse px qx pu ru ne sr).2
  have f := (s.inverse px qx pu lu ne sl).2
  have g : (s.height p r - s.height p l)*(s.m q - s.m p) =
      -((invAt x.1 (s.angle q r) - invAt x.1 (s.angle q l))*(u.1 - x.1)) := by
    linear_combination e - f
  rw [← abs_mul,← abs_mul,g,abs_neg]

/-- Endpoints maximizing the height difference are chosen once per axis. -/
theorem wide (p : A) (u : Point) (h : (s.fiber p u).Nonempty) :
    ∃ r ∈ s.fiber p u, ∃ l ∈ s.fiber p u, ∀ a ∈ s.fiber p u, ∀ b ∈ s.fiber p u,
      |s.height p a - s.height p b| ≤ |s.height p r - s.height p l| := by
  obtain ⟨⟨r,l⟩,m,k⟩ := exists_max_image _ (fun e : A × A => |s.height p e.1 - s.height p e.2|)
    (show ((s.fiber p u) ×ˢ (s.fiber p u)).Nonempty from
      ⟨(h.choose,h.choose),mem_product.mpr ⟨h.choose_spec,h.choose_spec⟩⟩)
  exact ⟨r,(mem_product.mp m).1,l,(mem_product.mp m).2,fun a ha b hb => k (a,b) (mem_product.mpr ⟨ha,hb⟩)⟩

#print axioms through
#print axioms inverse
#print axioms distance
#print axioms wide
end OrchardAudit86.Sweep.Lines
