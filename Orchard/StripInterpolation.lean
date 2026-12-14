import Orchard.StripRun
import Orchard.ConicSections
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A full cubic through nine or fewer points

A nonzero coefficient vector is obtained by rank-nullity. Two different
exact triples through a pivot and a partner in a third direction prevent
any nonzero equation of degree at most two from containing the seed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

open OrchardPlane (Form)

variable {S A : Finset Point} {p x y z : Point} {d : Run}

private def cubicOf (a : Fin 10 → ℝ) : Form ℝ :=
  ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9⟩

private def evaluate (A : Finset Point) : (Fin 10 → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun a x := (cubicOf a).value x.val.1 x.val.2
  map_add' a b := by
    funext x
    simp only [Pi.add_apply,cubicOf,Form.value]
    ring1
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,cubicOf,Form.value]
    ring1

private theorem lower_degree {a : Fin 10 → ℝ} (ha : a ≠ 0) (hf : ¬ (cubicOf a).full) :
    ∃ Q : Quad, Q.Nonzero ∧ ∀ x y, (cubicOf a).value x y = Q.value x y := by
  simp only [cubicOf,Form.full,ne_eq,not_or,not_not] at hf
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hf
  let Q : Quad := ⟨a 4,a 5,a 6,a 7,a 8,a 9⟩
  refine ⟨Q,?_,?_⟩
  · by_contra hn
    have hz (x y : ℝ) : Q.value x y = 0 := by_contra fun h => hn ⟨x,y,h⟩
    have h₄ := hz 1 0
    have h₅ := hz (-1) 0
    have h₆ := hz 0 1
    have h₇ := hz 0 (-1)
    have h₈ := hz 1 1
    have h₉ := hz 0 0
    dsimp only [Q,Quad.value] at h₄ h₅ h₆ h₇ h₈ h₉
    apply ha
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    change a i = 0
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · intro x y
    simp only [cubicOf,Form.value,h₀,h₁,h₂,h₃,Q,Quad.value]
    ring1

theorem interpolate (hc : A.card ≤ 9)
    (hq : ∀ Q : Quad, Q.Nonzero → (∀ x ∈ A, Q.On x) → False) :
    ∃ F : Form ℝ, F.full ∧ ∀ x ∈ A, F.value x.1 x.2 = 0 := by
  have hr : Module.finrank ℝ (A → ℝ) < Module.finrank ℝ (Fin 10 → ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := evaluate A) hr)
  have hz (x : Point) (hx : x ∈ A) : (cubicOf a).value x.1 x.2 = 0 :=
    congrFun (LinearMap.mem_ker.mp ha) ⟨x,hx⟩
  refine ⟨cubicOf a,?_,hz⟩
  by_contra he
  obtain ⟨Q,hQ,heq⟩ := lower_degree hn he
  exact hq Q hQ (fun x hx => (heq x.1 x.2).symm.trans (hz x hx))

private theorem factor_of_triple {l m : Set Point} (hl : IsLine l) (hm : IsLine m)
    (h : Regular S p x y) (hp : p ∈ l ∨ p ∈ m)
    (hx : x ∈ l ∨ x ∈ m) (hy : y ∈ l ∨ y ∈ m) :
    line p x = l ∨ line p x = m := by
  have eqn {L : Set Point} (hL : IsLine L) (hp' : p ∈ L) (hx' : x ∈ L) :
      line p x = L := (line_unique hL hp' hx' h.pq).symm
  rcases hp with hp | hp
  · by_cases hh : x ∈ l
    · exact Or.inl (eqn hl hp hh)
    have hx' := hx.resolve_left hh
    have hy' := hy.resolve_left fun hy' => hh (h.swap_last.through hl hp hy').2
    exact Or.inr (eqn hm (h.swap.swap_last.through hm hx' hy').2 hx')
  · by_cases hh : x ∈ m
    · exact Or.inr (eqn hm hp hh)
    have hx' := hx.resolve_right hh
    have hy' := hy.resolve_right fun hy' => hh (h.swap_last.through hm hp hy').2
    exact Or.inl (eqn hl (h.swap.swap_last.through hl hx' hy').2 hx')

theorem Run.Valid.no_quad (h : d.Valid S p) (Q : Quad) (hq : Q.Nonzero) (hp : Q.On p)
    (hq₀ : Q.On (d.q 0)) (hr₀ : Q.On (d.r 0))
    (hq₁ : Q.On (d.q 1)) (hr₁ : Q.On (d.r 1)) (hq₂ : Q.On (d.q 2)) : False := by
  have hn := h.five
  have h₀ := h.central 0 (by omega)
  have h₁ := h.central 1 (by omega)
  obtain ⟨l,m,hl,hm,hu⟩ := Quad.split hq (fun hf => hf.regular h₀ hp hq₀ hr₀)
  have he₀ := factor_of_triple hl hm h₀ (hu _ hp) (hu _ hq₀) (hu _ hr₀)
  have he₁ := factor_of_triple hl hm h₁ (hu _ hp) (hu _ hq₁) (hu _ hr₁)
  have ht := hu _ hq₂
  have hne := h.distinct 0 1 (by omega) (by omega) (by decide)
  have he₂ : d.q 2 ∉ line p (d.q 0) :=
    fun hx => h.distinct 0 2 (by omega) (by omega) (by decide)
      (line_unique ⟨p,d.q 0,h₀.pq,rfl⟩ (left_mem_line _ _) hx (h.central 2 (by omega)).pq)
  have he₃ : d.q 2 ∉ line p (d.q 1) :=
    fun hx => h.distinct 1 2 (by omega) (by omega) (by decide)
      (line_unique ⟨p,d.q 1,h₁.pq,rfl⟩ (left_mem_line _ _) hx (h.central 2 (by omega)).pq)
  grind

end Orchard.RealRows

#print axioms Orchard.RealRows.interpolate
#print axioms Orchard.RealRows.Run.Valid.no_quad
