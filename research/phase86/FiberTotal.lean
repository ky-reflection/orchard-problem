import research.phase86.PoleStepGrids
import research.phase86.RibbonGP
import research.phase86.GPMain

namespace OrchardAudit86.GP.Local.Grids
open Finset Orchard Sweep
open scoped Classical
noncomputable section

theorem impossible {U V u v x y z w : ℝ} (a : x < y) (b : y < z) (c : z < w)
    (h₁ : V*|u-x| < U*|v-x|) (h₂ : U*|v-y| < V*|u-y|)
    (h₃ : V*|u-z| < U*|v-z|) (h₄ : U*|v-w| < V*|u-w|)
    (hu : 0 ≤ U) (hv : 0 ≤ V) : False := by
  have p := pow_lt_pow_left₀ h₁ (by positivity) (by decide : (2:ℕ) ≠ 0)
  have q := pow_lt_pow_left₀ h₂ (by positivity) (by decide : (2:ℕ) ≠ 0)
  have r := pow_lt_pow_left₀ h₃ (by positivity) (by decide : (2:ℕ) ≠ 0)
  have t := pow_lt_pow_left₀ h₄ (by positivity) (by decide : (2:ℕ) ≠ 0)
  simp only [mul_pow,sq_abs] at p q r t
  apply quadratic_no_abab (V^2 - U^2) (2*(v*U^2-u*V^2)) (u^2*V^2-v^2*U^2)
    x y z w a b c <;> linarith only [p,q,r,t]

variable {A : Type} {C : Type*} {s : Lines A} {S : Finset C} {center : C → Point}
    (D : Grids s S center)

def Arm (s : Lines A) (p : A) (x u : Point) : Prop :=
  p ∈ s.hits x.1 x.2 ∧ (s.hits x.1 x.2).card = 3 ∧
  p ∈ s.hits u.1 u.2 ∧ 4 ≤ (s.hits u.1 u.2).card ∧ s.Fan p x u

set_option maxHeartbeats 800000 in
theorem arm {k : ℕ} (hk : 2 ≤ k) (hl : D.Long (k^3)) {p : A} {x u : Point}
    (h : Seen S D.config.table center id p x (p,u)) : Arm s p x u := by
  obtain ⟨i,hi,rfl,ht,_⟩ := h
  have lb := (D.length_lower hl i hi).trans (D.physical.smallest i hi (p,u) ht)
  change ((k^3:ℕ):ℝ) ≤ ((s.hits u.1 u.2).card : ℝ) at lb
  have h₄ : 4 ≤ k^3 := le_trans (by decide : 4 ≤ 2^3) (Nat.pow_le_pow_left hk 3)
  exact ⟨D.physical.on_center i hi (p,u) ht,D.physical.hits i hi,
    D.physical.on_ticket (p,u) (D.physical.present i hi (p,u) ht),
    h₄.trans (Nat.cast_le (α := ℝ) |>.mp lb),D.fan i hi (p,u) ht⟩

theorem nested {k : ℕ} (hk : 2 ≤ k) (hl : D.Long (k^3)) :
    Nested S D.config.table center id := by
  rintro p x y z w ⟨a,u⟩ ⟨b,v⟩ ax by' az bw e f g
  have ha : a = p := by obtain ⟨_,_,_,_,h⟩ := ax; exact h
  have hb : b = p := by obtain ⟨_,_,_,_,h⟩ := by'; exact h
  subst a b
  by_cases ne : u = v
  · rw [ne]
  obtain ⟨px,hx,pu,hu,fx⟩ := D.arm hk hl ax
  obtain ⟨py,hy,pv,hv,fy⟩ := D.arm hk hl by'
  obtain ⟨pz,hz,_,_,fz⟩ := D.arm hk hl az
  obtain ⟨pw,hw,_,_,fw⟩ := D.arm hk hl bw
  have ex (m : Point) (h : s.Fan p m u) : (s.fiber p u).Nonempty := by
    obtain ⟨_,_,a,ha,_⟩ := h
    exact ⟨a,ha⟩
  have ey : (s.fiber p v).Nonempty := by
    obtain ⟨_,_,b,hb,_⟩ := fy
    exact ⟨b,hb⟩
  obtain ⟨i,hi,j,hj,U⟩ := s.wide p u (ex x fx)
  obtain ⟨l,hl',r,hr,V⟩ := s.wide p v ey
  exact (impossible e f g
    (Lines.width_lt D.inject pu pv px hu hv hx ne fx U hl' hr)
    (Lines.width_lt D.inject pv pu py hv hu hy (Ne.symm ne) fy V hi hj)
    (Lines.width_lt D.inject pu pv pz hu hv hz ne fz U hl' hr)
    (Lines.width_lt D.inject pv pu pw hv hu hw (Ne.symm ne) fw V hi hj)
    (abs_nonneg _) (abs_nonneg _)).elim

theorem count [Nonempty A] {k M : ℕ} (hk : 2 ≤ k) (hl : D.Long (k^3))
    (hn : 4 ≤ s.labels.card) (hm : k^2*M ≤ s.labels.card)
    (hu : ∀ x ∈ S, (s.hits (D.u x).2.1 (D.u x).2.2).card ≤ M) :
    k*S.card ≤ 2*gpConstant 6 routeFactor * s.labels.card^2 := by
  apply D.physical.bridge (D.physical.routing (D.nested hk hl)) hn hk hm
  · intro x hx
    simpa using D.length_lower hl x hx
  intro x hx
  exact Nat.cast_le.mpr (hu x hx)

#print axioms impossible
#print axioms arm
#print axioms nested
#print axioms count
end
end OrchardAudit86.GP.Local.Grids
