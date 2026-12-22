import Orchard.RunReverse
import Orchard.StripJoin
import Orchard.CrossWidth

/-!
# A deep occurrence recognises the entire transverse strip

Only the returning occurrence needs two columns on both sides.
The other occurrence may be the first or last column. Either string
can contain the returning pivot.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {p q : Point} {d e : Run} {i j k : ℕ} {F : Form ℝ}

theorem Joined.inside (h : Joined S p q d e k) (hf : Supports q e.partners F)
    (hl : F.noLine) : d.region p ⊆ smoothSet S F := by
  obtain ⟨G,hg,hu,hv⟩ := h.mid.valid.row_equation
  have hz : d.Prefix p G d.m :=
    ⟨hg.2.1,hu,hv,fun _ hj => hg.2.2 _ (Run.q_mem hj),fun _ hj => hg.2.2 _ (Run.r_mem hj)⟩
  have he := h.shared hg.1 hz
  have ht := h.valid.path.subset.trans (erase_subset _ _)
  have hh : ∀ x, ZeroAt G x → ZeroAt F x :=
    fun _ => hf.transfer hl ht h.valid.path.size he
  exact h.mid.valid.row_smooth ⟨hf.1,hh _ hg.2.1,fun t hv => hh t (hg.2.2 t hv)⟩ hl

namespace Interior

variable (h : Interior S p q d i)
include h

theorem initial_inside (hs : Spans S) (h₀ : 0 < i) (h₁ : i+3 < d.m)
    (he : e.Valid S q) (ht : e.Traced S q) (hp : e.q 0 = p)
    (hf : Supports q e.partners F) (hl : F.noLine) : d.region p ⊆ smoothSet S F := by
  have hx := h.bases hs (he.initial_tip ht hp).swap.base
  rcases hx with hx|hx
  · let k := d.m-4-i
    have hk : d.m-3-i = k+1 := by dsimp [k]; omega
    have hr := h.rev
    rw [hk] at hr
    have hr' : Joined S p q d.rev e k := by
      refine ⟨hr,?_,he,ht,hp,?_⟩
      · change k+4 < d.m
        dsimp [k]
        omega
      change e.r 1 = d.r (d.m-1-(k+3))
      rwa [show d.m-1-(k+3) = i by dsimp [k]; omega]
    simpa only [Run.region_rev] using hr'.inside hf hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  have hr : Joined S p q d e k := ⟨h,h₁,he,ht,hp,hx⟩
  exact hr.inside hf hl

theorem first_inside (hs : Spans S) (h₀ : 0 < i) (h₁ : i+3 < d.m)
    (he : e.Valid S q) (ht : e.Traced S q) (hj : j < e.m) (hp : e.q j = p)
    (hf : Supports q e.partners F) (hl : F.noLine) : d.region p ⊆ smoothSet S F := by
  by_cases left : j = 0
  · subst j
    exact h.initial_inside hs h₀ h₁ he ht hp hf hl
  by_cases right : j+1 = e.m
  · have hp' : e.rev.q 0 = p := by
      change e.q (e.m-1-0) = p
      rwa [show e.m-1-0 = j by omega]
    exact h.initial_inside hs h₀ h₁ he.rev ht.rev hp' (by rwa [Run.partners_rev]) hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero left
  have he' : Interior S q p e k := ⟨he,ht,by omega,hp⟩
  exact he'.transverse_inside hs h hf hl (.inr ⟨h₀,h₁⟩)

theorem deep_inside (hs : Spans S) (h₀ : 0 < i) (h₁ : i+3 < d.m)
    (he : e.Valid S q) (ht : e.Traced S q) (hp : p ∈ e.partners)
    (hf : Supports q e.partners F) (hl : F.noLine) : d.region p ⊆ smoothSet S F := by
  rcases Run.partners_cases hp with ⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
  · exact h.first_inside hs h₀ h₁ he ht hj hj' hf hl
  exact h.first_inside hs h₀ h₁ he.flip ht.flip hj hj' (by rwa [Run.partners_flip]) hl

end Interior
end Orchard.RealRows

#print axioms Orchard.RealRows.Joined.inside
#print axioms Orchard.RealRows.Interior.deep_inside
