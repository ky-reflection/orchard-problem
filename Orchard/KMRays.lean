import Orchard.KMFrame

/-!
# Paired interior rays from opposite corners

An interior point off the diagonal cannot share a corner ray with an
axis point or a different corner. Its partners along the two pencils
therefore remain in the interior. Height ratios on these rays agree
with the corresponding axial coordinate ratios.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM
variable {S : Finset Point} {u v p a b q x y z : Point}

theorem Matching.inner_avoids_axis (h : Matching S) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (hl : line u v ∈ ordinaryLines S)
    (hp : p ∈ exposedAt S (line u v)) (hx : x ∈ interior S u v) :
    u ∉ line p x ∧ v ∉ line p x := by
  obtain ⟨c,m,g⟩ := h.chart hu hv huv hl
  obtain ⟨he,hf⟩ := (h.inner hu hv huv hl g).2 _ hx _ hp
  have hp' := (mem_off.mp (exposed_off hp)).2
  have hx' := (mem_off.mp (mem_sdiff.mp hx).1).2
  have hc := (mem_off.mp g.third).2
  exact ⟨coord_ne_line hc hp' hx' he,
    coord_ne_line (outside_swap hc) (outside_swap hp') (outside_swap hx') hf⟩

theorem opposite_slot (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hp : p ∈ exposedAt S (line u v)) (ha : a ∈ exposedAt S (line u v)) (hn : u ∉ line p a) :
    slot S (line u v) u p ≠ slot S (line u v) u a := by
  intro e
  have h := on_pencil_of_equal_slot (mem_pointsOn.mpr ⟨hu,left_mem_line _ _⟩)
    (mem_pointsOn.mpr ⟨hv,right_mem_line _ _⟩) huv hp ha e
  exact area_ne_iff.mpr hn (area_eq_zero.mpr h)

theorem Matching.inner_ray (h : Matching S) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (hl : line u v ∈ ordinaryLines S)
    (hp : p ∈ exposedAt S (line u v)) (ha : a ∈ exposedAt S (line u v))
    (hu' : u ∉ line p a) (hv' : v ∉ line p a) (hx : x ∈ interior S u v)
    (hx' : x ∉ line p a) (hy : y ∈ S) (hpy : p ≠ y) (hxy : y ∈ line p x) :
    y ∈ interior S u v := by
  obtain ⟨hu₀,hv₀⟩ := h.inner_avoids_axis hu hv huv hl hp hx
  have hp₀ : p ≠ x := fun e => hx' (e ▸ left_mem_line p a)
  have he := line_unique (l := line p x) ⟨_,_,hp₀,rfl⟩ (left_mem_line _ _) hxy hpy
  rw [he] at hu₀ hv₀
  have hy₀ : y ∉ line u v := by
    intro hy'
    have hn := (mem_ordinaryLines.mp hl).2
    have h₃ : 2 < (pointsOn S (line u v)).card := two_lt_card.mpr
      ⟨u,mem_pointsOn.mpr ⟨hu,left_mem_line _ _⟩,v,mem_pointsOn.mpr ⟨hv,right_mem_line _ _⟩,
        y,mem_pointsOn.mpr ⟨hy,hy'⟩,huv,fun e => hu₀ (e.symm ▸ right_mem_line p y),
        fun e => hv₀ (e.symm ▸ right_mem_line p y)⟩
    omega
  refine mem_sdiff.mpr ⟨mem_off.mpr ⟨hy,hy₀⟩,?_⟩
  intro hy'
  have hf : y = a := by
    have hu₁ := opposite_slot hu hv huv hp ha hu'
    have hu₂ := opposite_slot hu hv huv hp hy' hu₀
    have hv₁ : slot S (line u v) v p ≠ slot S (line u v) v a := by
      intro e
      have hr := on_pencil_of_equal_slot (mem_pointsOn.mpr ⟨hv,right_mem_line u v⟩)
        (mem_pointsOn.mpr ⟨hu,left_mem_line _ _⟩) huv.symm hp ha e
      exact area_ne_iff.mpr hv' (area_eq_zero.mpr hr)
    have hv₂ : slot S (line u v) v p ≠ slot S (line u v) v y := by
      intro e
      have hr := on_pencil_of_equal_slot (mem_pointsOn.mpr ⟨hv,right_mem_line u v⟩)
        (mem_pointsOn.mpr ⟨hu,left_mem_line _ _⟩) huv.symm hp hy' e
      exact area_ne_iff.mpr hv₀ (area_eq_zero.mpr hr)
    have hb {i j k : Bool} (hi : i ≠ j) (hj : i ≠ k) : k = j := by
      cases i <;> cases j <;> cases k <;> simp_all
    exact corner_inj (mem_pointsOn.mpr ⟨hu,left_mem_line u v⟩)
      (mem_pointsOn.mpr ⟨hv,right_mem_line _ _⟩) huv hy' ha (Prod.ext (hb hu₁ hu₂) (hb hv₁ hv₂))
  rw [hf] at he
  exact hx' (he ▸ right_mem_line p x)

namespace Frame
variable (h : Frame S u v p a b q)
include h

theorem pos_height_inj (hx : x ∈ off S u v) (hy : y ∈ off S u v)
    (hx' : pos u v p a x = pos u v p a y)
    (hz : height u v p a b x = height u v p a b y) : x = y := by
  have he : pos v u p a x = pos v u p a y := by
    rw [h.height_vectors (mem_off.mp hx).2,h.height_vectors (mem_off.mp hy).2,hx',hz]
  exact grid_inj h.po S hx hy (Prod.ext ((pos_eq_coord h.ao h.un).mp hx')
    ((pos_eq_coord h.flip.ao h.flip.un).mp he))

theorem ray_p (hx : x ∈ interior S u v) (hy : y ∈ interior S u v)
    (hxy : y ∈ line p x) (hx' : x ∉ line p a) :
    pos u v p a y * height u v p a b x = pos u v p a x * height u v p a b y := by
  obtain ⟨k,hk⟩ := value_affine h.po h.ao h.un h.bo h.bn p x
  have h₁ := hk x (mem_off.mp (mem_sdiff.mp hx).1).2
  have h₂ := hk y (mem_off.mp (mem_sdiff.mp hy).1).2
  have hp : value u v p x p = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (left_mem_line _ _),zero_div]
  have hx₀ : value u v p x x = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (right_mem_line _ _),zero_div]
  have hy₀ : value u v p x y = 0 := by rw [value,area_cycle,area_eq_zero.mpr hxy,zero_div]
  have ha₀ : value u v p x a ≠ 0 := by
    rw [value_ne h.ao,← area_ne_iff,area_cycle,area_swap,neg_ne_zero,ne_eq,area_eq_zero]
    exact hx'
  rw [hp,mul_zero,zero_add,hx₀] at h₁
  rw [hp,mul_zero,zero_add,hy₀] at h₂
  apply mul_right_cancel₀ ha₀
  linear_combination height u v p a b y * h₁ - height u v p a b x * h₂

theorem ray_a (hx : x ∈ interior S u v) (hy : y ∈ interior S u v)
    (hxy : y ∈ line a x) (hx' : x ∉ line p a) :
    (1-pos u v p a y) * height u v p a b x =
      (1-pos u v p a x) * height u v p a b y := by
  obtain ⟨k,hk⟩ := value_affine h.po h.ao h.un h.bo h.bn a x
  have h₁ := hk x (mem_off.mp (mem_sdiff.mp hx).1).2
  have h₂ := hk y (mem_off.mp (mem_sdiff.mp hy).1).2
  have ha : value u v a x a = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (left_mem_line _ _),zero_div]
  have hx₀ : value u v a x x = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (right_mem_line _ _),zero_div]
  have hy₀ : value u v a x y = 0 := by rw [value,area_cycle,area_eq_zero.mpr hxy,zero_div]
  have hp₀ : value u v a x p ≠ 0 := by
    rw [value_ne h.po,← area_ne_iff,ne_eq,area_eq_zero]
    exact hx'
  rw [ha,mul_zero,add_zero,hx₀] at h₁
  rw [ha,mul_zero,add_zero,hy₀] at h₂
  apply mul_right_cancel₀ hp₀
  linear_combination height u v p a b y * h₁ - height u v p a b x * h₂

end Frame
end Orchard.KM

#print axioms Orchard.KM.Matching.inner_ray
#print axioms Orchard.KM.Frame.ray_p
