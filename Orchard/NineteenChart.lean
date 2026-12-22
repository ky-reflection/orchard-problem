import Orchard.Nineteen
import Orchard.Chart

/-!
# Homogeneous provenance of the 19-point affine table

The lower bound uses the affine table directly. This independent check
also recovers it from the six seed vectors and the two cyclic rotations
of the projective realization in the manuscript.
-/

noncomputable section

namespace Orchard.Nineteen

structure Seed where
  x : Coeff
  y : Coeff
  z : Coeff

namespace Seed

def rotate (p : Seed) : Seed := ⟨p.z, p.x, p.y⟩

def swap (p : Seed) : Seed := ⟨p.y, p.x, p.z⟩

def eval (p : Seed) (t : ℝ) : Homogeneous := ⟨p.x.eval t, p.y.eval t, p.z.eval t⟩

def den (p : Seed) : Coeff :=
  ⟨2*p.x.a + 4*p.y.a + p.z.a, 2*p.x.b + 4*p.y.b + p.z.b, 2*p.x.c + 4*p.y.c + p.z.c⟩

theorem eval_den (p : Seed) (t : ℝ) : p.den.eval t = (p.eval t).den 2 4 := by
  simp only [den, Coeff.eval, eval, Homogeneous.den, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

end Seed

/--
Write `y = 3t` and `x = 6 − 3t²` in the manuscript's six seed vectors.
Here `a = P₁/3` and `b = 2P₂/3`. The composite of reflection followed by
rotation interchanges the first two coordinates.
-/
def seed (i : Fin 19) : Seed :=
  let a : Seed := ⟨⟨2,0,-1⟩, ⟨0,1,0⟩, ⟨-1,-1,1⟩⟩
  let b : Seed := ⟨⟨-1,0,1⟩, ⟨2,1,-1⟩, ⟨1,-1,0⟩⟩
  let one : Coeff := ⟨1,0,0⟩
  let p : Seed :=
    match i.val % 6 with
    | 0 => ⟨Coeff.zero, one, ⟨-1,0,0⟩⟩
    | 1 => a
    | 2 => b
    | 3 => ⟨Coeff.zero, Coeff.zero, one⟩
    | 4 => b.swap
    | _ => a.swap
  match i.val / 6 with
  | 0 => p
  | 1 => p.rotate
  | 2 => p.rotate.rotate
  | _ => ⟨one, one, one⟩

theorem chart_checked : ∀ i : Fin 19,
    (seed i).den.norm ≠ 0 ∧
    (coords i).1.mul (seed i).den = Coeff.mul ⟨84,0,0⟩ (seed i).x ∧
    (coords i).2.mul (seed i).den = Coeff.mul ⟨84,0,0⟩ (seed i).y := by
  decide +kernel

def projective (t : ℝ) (i : Fin 19) : Homogeneous := (seed i).eval t

def stretch (p : Point) : Point := (84*p.1, 84*p.2)

variable {t : ℝ} (ht : cubic t = 0)
include ht

theorem avoids (i : Fin 19) : (projective t i).den 2 4 ≠ 0 := by
  rw [projective, ← Seed.eval_den]
  exact Coeff.eval_ne_zero ht (chart_checked i).1

theorem valid (i : Fin 19) : (projective t i).Valid := by
  unfold Homogeneous.Valid
  by_contra! h
  apply avoids ht i
  simp [Homogeneous.den, h.1, h.2.1, h.2.2]

theorem chart_eq (i : Fin 19) : point t i = stretch ((projective t i).affine 2 4) := by
  obtain ⟨_, hx, hy⟩ := chart_checked i
  have h₁ := congrArg (fun x => Coeff.eval x t) hx
  have h₂ := congrArg (fun x => Coeff.eval x t) hy
  have h84 : Coeff.eval ⟨84,0,0⟩ t = 84 := by norm_num [Coeff.eval]
  simp only [Coeff.eval_mul ht, h84, Seed.eval_den] at h₁ h₂
  apply Prod.ext
  · simp only [point, stretch, Homogeneous.affine, ← mul_div_assoc]
    exact (eq_div_iff (avoids ht i)).mpr h₁
  · simp only [point, stretch, Homogeneous.affine, ← mul_div_assoc]
    exact (eq_div_iff (avoids ht i)).mpr h₂

theorem projective_distinct (i j : Fin 19) (h : i ≠ j) :
    ¬ Homogeneous.Proportional (projective t i) (projective t j) := by
  intro he
  have h' := (Homogeneous.affine_eq_iff (avoids ht i) (avoids ht j)).mpr he
  apply h
  apply injective ht
  rw [chart_eq ht i, chart_eq ht j, h']

omit ht in
private theorem stretch_collinear (p q r : Point) :
    Collinear (stretch p) (stretch q) (stretch r) ↔ Collinear p q r := by
  simp only [Collinear, stretch, ← mul_sub, mul_mul_mul_comm (84 : ℝ) _ (84 : ℝ)]
  exact ⟨mul_left_cancel₀ (by norm_num), fun h => congrArg _ h⟩

theorem det_iff (i j k : Fin 19) :
    Homogeneous.det (projective t i) (projective t j) (projective t k) = 0 ↔
      marked i j k = true := by
  rw [← Homogeneous.collinear_affine_iff (avoids ht i) (avoids ht j) (avoids ht k),
    ← stretch_collinear, ← chart_eq ht i, ← chart_eq ht j, ← chart_eq ht k]
  exact collinear_iff ht i j k

end Orchard.Nineteen

#print axioms Orchard.Nineteen.chart_eq
#print axioms Orchard.Nineteen.projective_distinct
#print axioms Orchard.Nineteen.det_iff
