import research.translation.PWalk
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

theorem basis (ho : Normal O) :
    ∃ a b c s, s ≠ 0 ∧ joinRow c a = O.scale s ∧ det a b c ≠ 0 := by
  rcases ho.valid with x|y|z
  · refine ⟨⟨-O.z,0,O.x⟩,⟨1,0,0⟩,⟨-O.y,O.x,0⟩,O.x,x,?_,?_⟩
    · apply Homogeneous.ext <;> simp [joinRow,Homogeneous.scale]; ring
    simp [det,x]
  · refine ⟨⟨O.y,-O.x,0⟩,⟨0,1,0⟩,⟨0,-O.z,O.y⟩,O.y,y,?_,?_⟩
    · apply Homogeneous.ext <;> simp [joinRow,Homogeneous.scale]; ring
    simp [det,y]
  refine ⟨⟨0,O.z,-O.y⟩,⟨0,0,1⟩,⟨O.z,0,-O.x⟩,O.z,z,?_,?_⟩
  · apply Homogeneous.ext <;> simp [joinRow,Homogeneous.scale]; ring
  simp [det,z]

theorem det_j (a c X Y : Homogeneous) :
    det (joinRow c a) X Y = dot c X * dot a Y - dot c Y * dot a X := by
  simp only [det,joinRow,dot]; ring

theorem de (a p) : dot a (lift p) = form a p := by simp [dot,lift,form]

structure Pole (S : Finset Point) (O : Homogeneous) (g : Rechart) : Prop where
  scale : ∃ s, s ≠ 0 ∧ g.infinity = O.scale s
  finite : ∀ p ∈ S, O ≠ lift p → g.good p

theorem inf_eq (g : Rechart) : g.infinity = joinRow g.c g.a := by
  apply Homogeneous.ext <;>
    simp [Rechart.infinity,Rechart.back,Rechart.u,Rechart.v,Rechart.w,dot,joinRow] <;> ring

theorem chart (S) (o : Normal O) : ∃ g, Pole S O g := by
  obtain ⟨a,b,c,s,ns,e,h⟩ := basis o
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  obtain ⟨t,nt⟩ := (S.image (fun p => -form c p / form a p)).finite_toSet.exists_notMem
  let d := comb c a 1 t
  have nz : det a b d ≠ 0 := by
    rw [det_cycle,det_cycle]
    unfold d
    rw [ProjectiveCubic.det_comb,det_repeat,one_mul,mul_zero,add_zero,← det_cycle,← det_cycle]
    exact h
  let g : Rechart := ⟨a,b,d,nz⟩
  refine ⟨g,⟨s,ns,?_⟩,?_⟩
  · rw [inf_eq,← e]
    change joinRow d a = _
    apply Homogeneous.ext <;> simp [d,comb,joinRow] <;> ring
  intro p hp ne bad
  have eq : form c p + t*form a p = 0 := by
    change form (comb c a 1 t) p = 0 at bad
    simp only [form,comb] at bad ⊢
    linear_combination bad
  by_cases ha : form a p = 0
  · have hc : form c p = 0 := by simpa only [ha,mul_zero,add_zero] using eq
    obtain ⟨X,hx⟩ := ProjectiveCubic.independent_of_ne o (ProjectiveCubic.normal_lift p) ne
    have q := det_j a c (lift p) X
    rw [e,ProjectiveCubic.det_scale_left,de,de,hc,ha,zero_mul,mul_zero,sub_zero] at q
    exact (mul_ne_zero ns hx) q
  exact nt (mem_image.mpr ⟨p,hp,(div_eq_iff ha).mpr (by linarith)⟩)

namespace Pole
variable {g : Rechart} (h : Pole S O g)
include h
theorem col (hp : g.good p) (hq : g.good q) :
    (g.image p).1 = (g.image q).1 ↔ det O (lift p) (lift q) = 0 := by
  obtain ⟨s,n,e⟩ := h.scale
  have k := det_j g.a g.c (lift p) (lift q)
  rw [← inf_eq,e,ProjectiveCubic.det_scale_left,de,de,de,de] at k
  change form g.a p / form g.c p = form g.a q / form g.c q ↔ _
  rw [div_eq_div_iff hp hq,← mul_eq_zero_iff_left n,k,sub_eq_zero,mul_comm (form g.c p),
    mul_comm (form g.c q),eq_comm]
theorem same (o : Normal O) (a : IsLine A) (u : On O A) (v : p ∈ A) (w : q ∈ A)
    (n : O ≠ lift p) (hp : g.good p) (hq : g.good q) :
    (g.image p).1 = (g.image q).1 := (h.col hp hq).mpr ((through a o u v n).mpr w)
end Pole

end Orchard.RealRows.TheoremC.Pencil
