import Orchard.ArcAlpha
import Orchard.ArcRemote
import Orchard.ArcCongruence
import Orchard.ArcDegrees

/-!
# Every low-loss translation occurs on the short arc

If both neighbours of an omitted point are on the arc, the midpoint
on the other side of the circle costs an additional defect. The
parity budget excludes enough such midpoints to force an internal pair.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b x y z g : G} {A U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h hb

theorem midpoint_angle (hg : ((lostBy A g).card:ℤ) ≤ w.M)
    (hx : x ∈ A \ arcInside U ψ a b) (hy : x-g ∈ arcInside U ψ a b)
    (hz : x+g ∈ arcInside U ψ a b) :
    x ∈ U ∧ π - 2 * arcRadius w (w.c + arcPrice w κ A a b) ≤ |ψ x| := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  have h₁ := _root_.abs_le.mp (h.inside_bound hy)
  have h₂ := _root_.abs_le.mp (h.inside_bound hz)
  obtain ⟨hy,hy₁,hy₂⟩ := mem_arcInside.mp hy
  obtain ⟨hz,hz₁,hz₂⟩ := mem_arcInside.mp hz
  have hu := h.translated hb hg ha hz
  refine ⟨hu,?_⟩
  by_contra! he
  have ht := abs_lt.mp he
  have heq := h.pair_eq hu hu hy hz (by abel) (abs_lt.mpr (by
    constructor <;> linarith only [h₁,h₂,ht]))
  exact hn (mem_arcInside.mpr ⟨hu,by linarith only [hy₁,hz₁,heq],
    by linarith only [hy₂,hz₂,heq]⟩)

theorem low_internal (hg : ((lostBy A g).card:ℤ) ≤ w.M) :
    (arcSources (arcInside U ψ a b) g).Nonempty := by
  by_contra hn
  have hh := rep_lower A (arcInside U ψ a b) g
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_add] at hh
  have hl := hb.rep_count hg
  have ht := h.midpoint_test hb (by omega)
  have hq := h.remote_quota hb
  dsimp only at hq
  suffices 2 * (arcSources A g).card ≤ 3 * (A \ arcInside U ψ a b).card +
      (arcHeavy w κ A (A \ arcInside U ψ a b)).card by omega
  apply rep_upper hn
  intro x hx hy hz
  obtain ⟨hu,he⟩ := h.midpoint_angle hb hg hx hy hz
  obtain ⟨ha,ha',hr⟩ := h.radius
  have hr' := h.ready.2.2.2.2.1
  have hh := arc_midpoint_sq hr' ha ha'.le hr (h.abs_le x) he (h.sine _ hu)
  refine mem_filter.mpr ⟨hx,?_⟩
  by_contra! hc
  have hd : ((missingRow κ A x).card:ℤ) ≤ w.b+1 := by omega
  have hs := pow_le_pow_left₀ (by omega) hd 2
  linarith only [hs,hh,ht]

theorem initial_size :
    let s := ((A \ arcInside U ψ a b).card:ℤ)
    w.initial s ≤ ((arcFibre U ψ a).card:ℤ) ∧
    w.initial s ≤ ((arcFibre U ψ b).card:ℤ) := by
  intro s
  let X := arcSources (arcInside U ψ a b) (b-a)
  have hg := hb.light_difference h.ready h.left h.right
  have hx : w.initial s ≤ (X.card:ℤ) := by
    have hp := card_pos.mpr (h.low_internal hb hg)
    have hh := rep_lower A (arcInside U ψ a b) (b-a)
    have hr := hb.rep_count hg
    unfold OrchardFibre.Frame.initial X s
    omega
  have hy (x : G) (hx : x ∈ X) : x ∈ arcFibre U ψ a ∧ x+(b-a) ∈ arcFibre U ψ b := by
    obtain ⟨hx,hz⟩ := mem_arcSources.mp hx
    obtain ⟨ha,hb⟩ := h.endpoint_pair hx hz (by abel)
    exact ⟨mem_arcFibre.mpr ⟨(mem_arcInside.mp hx).1,ha⟩,
      mem_arcFibre.mpr ⟨(mem_arcInside.mp hz).1,hb⟩⟩
  refine ⟨hx.trans (Int.ofNat_le.mpr (card_le_card (fun _ hh => (hy _ hh).1))),
    hx.trans (Int.ofNat_le.mpr ?_)⟩
  exact card_le_card_of_injOn (fun x => x+(b-a)) (fun x hh => (hy x hh).2)
    (fun _ _ _ _ he => add_right_cancel he)

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.midpoint_angle
#print axioms Orchard.ArcWindow.low_internal
#print axioms Orchard.ArcWindow.initial_size
