import research.translation.PTranslation
import research.translation.PSegments

/-! Compatibility in one pencil, and affine transport of surviving
segments under a second choice of the line at infinity. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace Rechart
open ProjectiveCubic (dot)
open Homogeneous (lift)

variable {S : Finset Point} {T : Triples} {g h : Rechart}

/-- Unused points at infinity may occur in S. Only the affine coordinates
of the actual witnesses have to be preserved. -/
theorem extend (g : Rechart) (S : Finset Point) :
    ∃ f : Point → Point, Set.InjOn f ↑S ∧ ∀ p, g.good p → f p = g.image p := by
  obtain ⟨a,ha⟩ := (S.image fun p => (g.image p).1).exists_le
  obtain ⟨b,hb⟩ := (S.image fun p => -p.1).exists_le
  let u := fun p : Point => (a+1+b+p.1,p.2)
  have large (p) (hp : p ∈ S) (q) (hq : q ∈ S) : g.image p ≠ u q := by
    intro e
    have h := congrArg Prod.fst e
    change (g.image p).1 = a+1+b+q.1 at h
    have h1 : (g.image p).1 ≤ a := ha _ (mem_image_of_mem _ hp)
    have h2 : -q.1 ≤ b := hb _ (mem_image_of_mem _ hq)
    linarith
  refine ⟨fun p => if g.good p then g.image p else u p,?_,fun _ h => ite_eq_left h⟩
  intro p hp q hq e
  change (if g.good p then g.image p else u p) = (if g.good q then g.image q else u q) at e
  split_ifs at e with h k k
  · exact g.image_inj h k e
  · exact (large p hp q hq e).elim
  · exact (large q hq p hp e.symm).elim
  have he := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  exact Prod.ext (add_left_cancel he) ey

/-- The chart is chosen before the triple. The witnessing runs, axes
and orientations may still vary with the triple. -/
theorem vertical (g : Rechart) (hw : ∀ p q r, T p q r →
    ∃ (d : Run) (i : ℕ) (b c : ℝ), Upright S g p d b c ∧ Upright S g p d.flip c b ∧
      0 < i ∧ i+1 < d.m ∧ d.q i = q ∧ d.r i = r) : Vertical S T := by
  obtain ⟨f,hf,fix⟩ := g.extend S
  refine ⟨f,step S g,hf,fun p _ => step_pos S g p,?_⟩
  intro p q r ht
  obtain ⟨d,i,b,c,h,k,hi,hj,rfl,rfl⟩ := hw p q r ht
  have vi : i < d.m := by omega
  obtain ⟨a,ea⟩ := h.first _ vi
  have e := (h.second _ vi).1
  rw [fix _ h.pivot,fix _ a,fix _ e]
  exact ⟨fun hn => h.ab (ea.symm.trans hn.symm),
    regular_col (h.valid.central _ vi) h.pivot a e,shift h k i hi hj⟩

def infinity (g : Rechart) := g.back ⟨0,1,0⟩

def intercept (g : Rechart) (r : Homogeneous) (x : ℝ) :=
  dot r (g.back ⟨x,0,1⟩)

theorem coord (g : Rechart) (r : Homogeneous) {p : Point} (hp : g.good p) :
    g.D * form r p = form g.c p *
      (g.intercept r (g.image p).1 + dot r g.infinity * g.Y p) := by
  have aux : (g.back (lift (g.image p))).scale (form g.c p) = (lift p).scale g.D := by
    rw [← back_scale,normalized _ hp,← map_lift,back_map]
  have e := congrArg (dot r) aux
  simp only [dot,Homogeneous.scale,lift,back] at e
  simp only [form,intercept,dot,infinity,back,Y]
  unfold form at e
  linear_combination -e

private theorem finite_vertical (g : Rechart) : (g.map g.infinity).y = g.D := by
  simp only [map,infinity,back,dot,u,v,w,D,Homogeneous.det]
  ring

theorem slope_ne (g h : Rechart) (hx : dot h.a g.infinity = 0) (hz : dot h.c g.infinity = 0) :
    dot h.b g.infinity ≠ 0 := by
  intro hy
  have e : h.map g.infinity = ⟨0,0,0⟩ := Homogeneous.ext hx hy hz
  have k := h.back_map g.infinity
  rw [e] at k
  have bad : g.infinity = ⟨0,0,0⟩ := by
    have nz : h.D ≠ 0 := h.nz
    have a := congrArg Homogeneous.x k
    have b := congrArg Homogeneous.y k
    have c := congrArg Homogeneous.z k
    simp only [back,dot,Homogeneous.scale,mul_zero,add_zero,eq_comm (a := (0:ℝ)),
      mul_eq_zero,nz,false_or] at a b c
    exact Homogeneous.ext a b c
  have ne := finite_vertical g
  rw [bad] at ne
  apply g.nz
  simpa [map,dot,D] using ne.symm

/-- A single finite anchor guarantees that the entire old axis survives.
The affine scale may depend on the axis; it never depends on the triple. -/
theorem transport (g h : Rechart) (hx : dot h.a g.infinity = 0) (hz : dot h.c g.infinity = 0)
    {p : Point} (gp : g.good p) (hp : h.good p) :
    ∃ a b s : ℝ, s ≠ 0 ∧ ∀ q, g.good q → (g.image q).1 = (g.image p).1 →
      h.good q ∧ (h.image q).1 = a ∧ h.Y q = b+s*g.Y q := by
  let k := g.intercept h.c (g.image p).1
  have ep := g.coord h.c gp
  rw [hz,zero_mul,add_zero] at ep
  have nz : k ≠ 0 := right_ne_zero_of_mul (ep.symm.trans_ne (mul_ne_zero g.nz hp))
  refine ⟨g.intercept h.a (g.image p).1 / k,g.intercept h.b (g.image p).1 / k,
    dot h.b g.infinity / k,div_ne_zero (g.slope_ne h hx hz) nz,?_⟩
  intro q gq eq
  have a := g.coord h.a gq
  have b := g.coord h.b gq
  have c := g.coord h.c gq
  rw [eq,hx,zero_mul,add_zero] at a
  rw [eq] at b
  rw [eq,hz,zero_mul,add_zero] at c
  change g.D * form h.c q = form g.c q * k at c
  have hq : form h.c q ≠ 0 := right_ne_zero_of_mul (c.trans_ne (mul_ne_zero gq nz))
  refine ⟨hq,?_,?_⟩
  · change form h.a q / form h.c q = _
    apply (div_eq_div_iff hq nz).mpr
    apply mul_left_cancel₀ (show g.D ≠ 0 from g.nz)
    linear_combination k*a - g.intercept h.a (g.image p).1*c
  · change form h.b q / form h.c q = _
    rw [div_mul_eq_mul_div,← add_div,div_eq_div_iff hq nz]
    apply mul_left_cancel₀ (show g.D ≠ 0 from g.nz)
    linear_combination k*b - (g.intercept h.b (g.image p).1 + dot h.b g.infinity * g.Y q)*c

#print axioms vertical
#print axioms transport
end Rechart
end Orchard.RealRows.TheoremC
