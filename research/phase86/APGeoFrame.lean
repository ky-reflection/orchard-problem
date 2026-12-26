import research.phase86.APGeo
import research.phase86.PoleStepOrder
import research.phase86.AnchorTrack

/-! Original affine points and a common pole. All coordinates are homogeneous
until the last division. No determinant of the observation map is assumed. -/
open Finset Orchard
namespace OrchardAudit86.APGeo
open Anchor PoleStep
open scoped Classical
noncomputable section

abbrev Vector := ℝ × ℝ × ℝ

def combine (U V O : Vector) (l : Label) : Vector :=
  (l.a*U.1+l.b*V.1+l.c*O.1, l.a*U.2.1+l.b*V.2.1+l.c*O.2.1,
    l.a*U.2.2+l.b*V.2.2+l.c*O.2.2)
def Represents (v : Vector) (p : Point) :=
  v.2.2 ≠ 0 ∧ p.1*v.2.2 = v.1 ∧ p.2*v.2.2 = v.2.1

structure Frame (S : Finset Point) where
  U : Vector
  V : Vector
  O : Vector
  lab : Point → Label
  normal : ∀ p ∈ S, Normal (lab p)
  actual : ∀ p ∈ S, Represents (combine U V O (lab p)) p

def slot (s : Bool) (t : ℝ) := if s then vert t else horiz t
def AtReal (F : Track) (t : ℝ) (q : Point) : Prop :=
  F.w*t+F.z ≠ 0 ∧ q.1*(F.w*t+F.z) = F.u*t+F.x ∧ q.2*(F.w*t+F.z) = F.v*t+F.y

theorem rep_unique {v : Vector} {p q : Point}
    (hp : Represents v p) (hq : Represents v q) : p = q :=
  Prod.ext (mul_right_cancel₀ hp.1 (hp.2.1.trans hq.2.1.symm))
    (mul_right_cancel₀ hp.1 (hp.2.2.trans hq.2.2.symm))

variable {S : Finset Point} {τ : ℝ} {p q : Point}

namespace Frame
variable (F : Frame S)

def labels := S.image F.lab
def track (s : Bool) : Track :=
  let A := if s then F.U else F.V
  ⟨-F.O.1,-F.O.2.1,-F.O.2.2,A.1,A.2.1,A.2.2⟩
def values (s : Bool) := if s then X F.labels else Y F.labels

theorem inj (hp : p ∈ S) (hq : q ∈ S) (e : F.lab p = F.lab q) : p = q := by
  have h := F.actual p hp
  rw [e] at h
  exact rep_unique h (F.actual q hq)

theorem norm (l : Label) (h : l ∈ F.labels) : Normal l := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact F.normal p hp

theorem mem_values (s : Bool) (t : ℝ) :
    t ∈ F.values s ↔ ∃ p ∈ S, F.lab p = slot s t := by
  cases s
  · exact mem_Y.trans mem_image
  · exact mem_X.trans mem_image

theorem read {s : Bool} {t : ℝ} (hq : q ∈ S) (he : F.lab q = slot s t) :
    AtReal (F.track s) t q := by
  have h := F.actual q hq
  rw [he] at h
  cases s <;> simp [Represents,AtReal,combine,track,slot,vert,horiz,mul_comm,add_comm] at h ⊢ <;>
    exact h

theorem track_at {s : Bool} {t : ℤ} (hq : q ∈ S) (he : F.lab q = slot s t) :
    (F.track s).At t q := F.read hq he

end Frame

def RealMaps (f : Track) (τ : ℝ) (p : Point) (t z : ℝ) :=
  f.a p*t+f.b p 0 = z*(f.c τ p*t+f.d τ p 0)

theorem real_map {f : Track} {t : ℝ} (cut : Cut S τ) (hp : p ∈ S)
    (hq : q ∈ S.erase p) (h : AtReal f t q) :
    f.c τ p*t+f.d τ p 0 ≠ 0 ∧ RealMaps f τ p t (slope τ p q) := by
  obtain ⟨dz,xz,yz⟩ := h
  have num : f.a p*t+f.b p 0 = (q.2-p.2)*(f.w*t+f.z) := by
    unfold Track.b Track.a
    push_cast
    linear_combination -yz
  have den : f.c τ p*t+f.d τ p 0 = offset τ p q*(f.w*t+f.z) := by
    unfold Track.d Track.c Track.a offset
    push_cast
    linear_combination -xz - τ*yz
  have off := cut _ hp _ (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  refine ⟨den ▸ mul_ne_zero off dz,?_⟩
  unfold RealMaps slope
  rw [num,den,← mul_assoc,div_mul_cancel₀ _ off]

theorem map_det {f : Track} {t u x y : ℝ} (ht : f.c τ p*t+f.d τ p 0 ≠ 0)
    (hu : f.c τ p*u+f.d τ p 0 ≠ 0)
    (hx : RealMaps f τ p t x) (hy : RealMaps f τ p u y) (hne : x ≠ y) :
    f.a p*f.d τ p 0 - f.b p 0*f.c τ p ≠ 0 := by
  intro h
  have hz : (x-y)*((f.c τ p*t+f.d τ p 0)*(f.c τ p*u+f.d τ p 0)) = 0 := by
    unfold RealMaps at hx hy
    linear_combination (f.c τ p*t+f.d τ p 0)*hy - (f.c τ p*u+f.d τ p 0)*hx + (t-u)*h
  exact mul_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero ht hu) hz

theorem slot_ne (s : Bool) (u v : ℝ) : slot s u ≠ slot (!s) v := by
  intro h
  have he := congrArg Label.a h
  cases s <;> norm_num [slot,vert,horiz] at he

theorem original_order {F : Frame S} {s : Bool} {t u v : ℝ} {q' : Point}
    (cut : Cut S τ) (hp : p ∈ S) (ep : F.lab p = slot (!s) v)
    (hq : q ∈ S.erase p) (hq' : q' ∈ S.erase p)
    (eq : F.lab q = slot s t) (eq' : F.lab q' = slot s u)
    (gap : Neighbors (columns S τ p) (slope τ p q) (slope τ p q')) :
    Neighbors (F.values s) t u := by
  obtain ⟨d,e⟩ := real_map cut hp hq (F.read (mem_erase.mp hq).2 eq)
  obtain ⟨d',e'⟩ := real_map cut hp hq' (F.read (mem_erase.mp hq').2 eq')
  let f := F.track s
  let m : M := ⟨f.a p,f.b p 0,f.c τ p,f.d τ p 0,map_det d d' e e' gap.2.2.1⟩
  have cov : Covers m (F.values s) (columns S τ p) := by
    intro a ha
    obtain ⟨z,hz,ez⟩ := (F.mem_values s a).mp ha
    have he : z ≠ p := fun h => slot_ne s a v (ez.symm.trans (h ▸ ep))
    have hz' := mem_erase.mpr ⟨he,hz⟩
    exact ⟨_,mem_image_of_mem (slope τ p) hz',(real_map cut hp hz' (F.read hz ez)).2⟩
  exact order_pullback cov ((F.mem_values _ _).mpr ⟨q,(mem_erase.mp hq).2,eq⟩)
    ((F.mem_values _ _).mpr ⟨q',(mem_erase.mp hq').2,eq'⟩) e e' gap

#print axioms rep_unique
#print axioms Frame.inj
#print axioms Frame.norm
#print axioms Frame.mem_values
#print axioms Frame.read
#print axioms Frame.track_at
#print axioms real_map
#print axioms map_det
#print axioms slot_ne
#print axioms original_order
end
end OrchardAudit86.APGeo
