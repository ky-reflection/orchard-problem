import research.translation.QuantizationLimit
import Orchard.PencilProjection

noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

/-- The fibre includes sites at infinity. Only the centre must be affine. -/
def sites (H : Finset Homogeneous) (p : Point) (l : Set Point) :=
  H.filter fun X => chord p X = l

def rays (H : Finset Homogeneous) (p : Point) :=
  (H.image (chord p)).filter fun l => (sites H p l).card = 3

theorem ray_iff : l ∈ rays H p ↔ (sites H p l).card = 3 := by
  refine mem_filter.trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sites H p l).card by omega)
  exact mem_image.mpr ⟨x,mem_filter.mp hx⟩

theorem lift_one : Function.Injective lift :=
  fun _ _ e => Prod.ext (congrArg Homogeneous.x e) (congrArg Homogeneous.y e)

theorem affine_rays (h : p ∉ A) : rays (A.image lift) p = incidentLines A p 3 := by
  have eq (x : Point) : chord p (lift x) = line p x := by
    simp [chord,Homogeneous.chordPoint,lift]
  ext l
  rw [ray_iff,mem_incidentLines (by decide : 2 ≤ 3)]
  have count {l : Set Point} (hl : IsLine l) (hp : p ∈ l) : (sites (A.image lift) p l).card =
      (pointsOn A l).card := by
    suffices e : sites (A.image lift) p l = (pointsOn A l).image lift by
      rw [e,card_image_of_injective _ lift_one]
    ext X
    simp only [sites,mem_filter,mem_image,mem_pointsOn]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,he⟩
      exact ⟨x,⟨hx,by rw [← he,eq]; exact right_mem_line _ _⟩,rfl⟩
    rintro ⟨x,⟨hx,hxl⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(eq x).trans (line_unique hl hp hxl (by grind)).symm⟩
  constructor
  · intro e
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < (sites (A.image lift) p l).card by omega)
    obtain ⟨m,rfl⟩ := mem_filter.mp hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    rw [eq] at e ⊢
    have hl : IsLine (line p x) := ⟨p,x,by grind,rfl⟩
    exact ⟨⟨hl,(count hl (left_mem_line _ _)).symm.trans e⟩,left_mem_line _ _⟩
  exact fun ⟨⟨hl,e⟩,hp⟩ => (count hl hp).trans e

variable {C : Curve} {B : Finset (Pt C)}

set_option maxHeartbeats 800000 in
private theorem third_rep {x y : Pt C} {Z : Homogeneous}
    (xy : x ≠ y) (hz : Normal Z) (zero : value C.F Z = 0)
    (nx : x.rep ≠ Z) (ny : y.rep ≠ Z) (col : det x.rep y.rep Z = 0) :
    (star x y).rep = Z := by
  obtain ⟨a,b,e⟩ := (Pt.independent xy).span col
  have na : a ≠ 0 := by
    intro h
    rw [h,comb_zero_left] at e
    exact ny (normal_unique y.normal hz e)
  have nb : b ≠ 0 := by
    intro h
    rw [h,comb_zero_right] at e
    exact nx (normal_unique x.normal hz e)
  have lin : a * D C.F x.rep y.rep + b * D C.F y.rep x.rep = 0 := by
    rw [e,value_comb,x.zero,y.zero] at zero
    apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination zero
  obtain ⟨c,d,f,g⟩ := (triple_star x y).linear xy
  have m : a*d-b*c = 0 := by
    rcases ProjectiveCubic.secant_nonzero C.full C.noLine (Pt.independent xy) x.zero y.zero with u|u
    · apply mul_right_cancel₀ u
      linear_combination d*lin - b*g
    · apply mul_right_cancel₀ u
      linear_combination a*g - c*lin
  by_contra ne
  obtain ⟨T,hT⟩ := independent_of_ne hz (star x y).normal (Ne.symm ne)
  exact hT (by rw [e,f,det_comb_comb,m,zero_mul])

theorem site_pair (hp : lift p ∉ B.image Pt.rep)
    (big : 1 < (sites (B.image Pt.rep) p l).card) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ gridDirection p x = l ∧ gridDirection p y = l ∧
      det x.rep y.rep (lift p) = 0 ∧
      sites (B.image Pt.rep) p l ⊆ {x.rep,y.rep,(star x y).rep} := by
  obtain ⟨X,hx,Y,hy,n⟩ := one_lt_card.mp big
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  obtain ⟨x,bx,rfl⟩ := mem_image.mp mx
  obtain ⟨y,by',rfl⟩ := mem_image.mp my
  have xy : x ≠ y := fun e => n (congrArg Pt.rep e)
  have dets (z : Pt C) (ez : chord p z.rep = l) : det x.rep z.rep (lift p) = 0 :=
    PencilAxes.direction_det (r := x) (q := z) (ex.trans ez.symm)
  refine ⟨x,bx,y,by',xy,ex,ey,dets y ey,?_⟩
  intro Z hZ
  obtain ⟨mz,ez⟩ := mem_filter.mp hZ
  obtain ⟨z,bz,rfl⟩ := mem_image.mp mz
  by_cases nx : x = z
  · simp [nx]
  by_cases ny : y = z
  · simp [ny]
  have ind := independent_of_ne x.normal (normal_lift p)
    (show x.rep ≠ lift p from fun e => hp (mem_image.mpr ⟨_,bx,e⟩))
  have v := (Pt.independent xy).same_line ind (det_repeat_outer _ _) (dets y ey)
  have eq := (star_collinear xy nx ny).mpr ((v _).mp (by
    rw [det_cycle,det_flip,← det_cycle,dets z ez,neg_zero]))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (congrArg Pt.rep eq.symm)))

theorem site_cap (par : Parent H) (hp : lift p ∉ H) (l : Set Point) :
    (sites H p l).card ≤ 3 := by
  obtain ⟨C,o,B,_,_,rfl⟩ := par
  by_contra! h
  obtain ⟨x,_,y,_,_,_,_,_,sub⟩ := site_pair hp (l := l) (by omega)
  have u := (card_le_card sub).trans (card_insert_le _ _)
  have v := card_insert_le y.rep ({(star x y).rep} : Finset _)
  rw [card_singleton] at v
  omega

theorem rays_marks (hp : lift p ∉ B.image Pt.rep) :
    rays (B.image Pt.rep) p ⊆ gridMarks B p := by
  intro l hl
  have e := ray_iff.mp hl
  obtain ⟨x,bx,y,by',xy,ex,ey,col,sub⟩ := site_pair hp (l := l) (by omega)
  have ne : C.F.value p.1 p.2 ≠ 0 := by
    intro h
    have eq := third_rep xy (normal_lift p) (by rw [value_lift,h])
      (fun u => hp (mem_image.mpr ⟨_,bx,u⟩)) (fun u => hp (mem_image.mpr ⟨_,by',u⟩)) col
    have sub' : sites (B.image Pt.rep) p l ⊆ {x.rep,y.rep} := by
      intro Z hz
      have m := sub hz
      rw [eq] at m
      have n : Z ≠ lift p := fun u => hp (u ▸ (mem_filter.mp hz).1)
      simpa only [mem_insert,mem_singleton,n,or_false] using m
    have u := (card_le_card sub').trans (card_insert_le _ _)
    rw [card_singleton,e] at u
    omega
  rw [gridMarks,ite_eq_right ne,mem_gridDirections]
  exact ⟨_,bx,_,by',xy,ex,ey⟩

end Spectrum
end Orchard.RealRows.TheoremC
