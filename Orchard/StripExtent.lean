import Orchard.StripGap

/-!
# Four transverse lengths at complementary columns

If the positive ray reaches the first string at time a, it reaches
its i-th entry at time a+i. On a transverse strip centred at that
entry this gives a strict bound on the positive extent. On the strip
centred at its mate the two partner strings must remain disjoint,
giving half the bound. A first contact on the second string exchanges
the roles. Complementary columns make the estimate independent of
which string was reached.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {S W : Finset Point} {p : Point} {κ : G} {g : Point → G}
  {d : Run} {i j a b c f n t : ℕ}

namespace Reach

variable (h : Reach X P Q R δ n)
include h

theorem misses (he : P + t • δ ∉ X) : n < t :=
  lt_of_not_ge fun hh => he (h.inside t hh)

theorem before (he : P + t • δ = Q) : n < t :=
  lt_of_not_ge fun hh => h.avoids t hh he

theorem before_double (he : P + t • δ = R) : 2*n < t := by
  by_contra! hn
  let x := min n t
  have hx : x ≤ n := by omega
  have hy : t-x ≤ n := by omega
  have ht : P + x • δ + (t-x) • δ = R := by
    rw [add_assoc,← add_smul,show x+(t-x)=t by omega,he]
  exact h.disjoint _ hx _ hy (eq_sub_iff_add_eq.mpr ht)

end Reach

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem four_extents {u : ℕ} (hu : u < d.m) (hg : Gap d W p g u) (hij : i+j+1 = d.m)
    (ha : Reach (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a)
    (hb : Reach (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) b)
    (hc : Reach (W.image g) (g p) (g (d.q j)) (g (d.r j)) (d.delta p g) c)
    (hf : Reach (W.image g) (g p) (g (d.r j)) (g (d.q j)) (d.delta p g) f) :
    2*(a+b+c+f) + 9 ≤ 6*u + 3*d.m := by
  rcases h.gap_end hg with he|he|he
  · have := ha.misses he
    have := hb.misses he
    have := hc.misses he
    have := hf.misses he
    omega
  · have hp (k : ℕ) (hk : k < d.m) : g p + (u+k) • d.delta p g = g (d.q k) := by
      have hh := h.first_translate (i := 0) (t := k) (by omega)
      rwa [zero_add,← he,add_assoc,← add_smul,eq_comm] at hh
    have hi := hp i (by omega)
    have hj := hp j (by omega)
    have := ha.before hi
    have := hb.before_double hi
    have := hc.before hj
    have := hf.before_double hj
    omega
  have hp (k l : ℕ) (hk : k+l+1 = d.m) :
      g p + (u+l) • d.delta p g = g (d.r k) := by
    have hh := h.second_translate (i := k) (t := l) (by omega)
    rw [show k+l=d.m-1 by omega,← he] at hh
    rw [add_smul,← add_assoc]
    exact eq_sub_iff_add_eq.mp hh
  have hi := hp i j hij
  have hj := hp j i (by omega)
  have := ha.before_double hi
  have := hb.before hi
  have := hc.before_double hj
  have := hf.before hj
  omega

theorem four_widths (hij : i+j+1 = d.m)
    (ha : Width (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a)
    (hb : Width (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) b)
    (hc : Width (W.image g) (g p) (g (d.q j)) (g (d.r j)) (d.delta p g) c)
    (hf : Width (W.image g) (g p) (g (d.r j)) (g (d.q j)) (d.delta p g) f) :
    a+b+c+f + 3*d.m + 2 ≤ 3*W.card := by
  have he := h.unused_card
  by_cases hu : (d.unused W g).card < d.m
  · obtain ⟨u,hu',gu⟩ := h.gap_exists hu
    have hflip : (d.flip.unused W g).card < d.flip.m := by rwa [Run.flip_unused]
    obtain ⟨v,hv',gv⟩ := h.flip.gap_exists hflip
    have hg := h.gap_sum hu gu gv
    obtain ⟨a₁,a₂,ha₁,ha₂,ea⟩ := ha.extent
    obtain ⟨b₁,b₂,hb₁,hb₂,eb⟩ := hb.extent
    obtain ⟨c₁,c₂,hc₁,hc₂,ec⟩ := hc.extent
    obtain ⟨f₁,f₂,hf₁,hf₂,ef⟩ := hf.extent
    have h₁ := h.four_extents (hu'.trans_lt hu) gu hij ha₁ hb₁ hc₁ hf₁
    rw [← h.flip_delta] at ha₂ hb₂ hc₂ hf₂
    have h₂ := h.flip.four_extents (hv'.trans_lt hflip) gv hij hb₂ ha₂ hf₂ hc₂
    change 2*(b₂+a₂+f₂+c₂) + 9 ≤ 6*v + 3*d.m at h₂
    omega
  have := ha.short
  have := hb.short
  have := hc.short
  have := hf.short
  have := h.model.card_labels
  omega

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Reach.before_double
#print axioms Orchard.RealRows.Labelled.four_extents
#print axioms Orchard.RealRows.Labelled.four_widths
