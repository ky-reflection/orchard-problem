import research.phase86.GPRoute
import research.phase86.GPIncidence
import research.phase86.GPBridge

/-! Phase 8.6 GP, finite quantitative statement. The input consists of
    physical label incidences, placement and orientation of the pole triples,
    plus a schedule for subsets of actual events. The rank estimate,
    richness summation, and pole graph bills are not numerical assumptions. -/
namespace OrchardAudit86.GP
open Finset Orchard
open scoped Classical
noncomputable section

def routeFactor : ℝ := 1073741848

theorem route_cost {t : ℝ} {N m n : ℕ} (ht : 1 ≤ t) (hn : t^6 ≤ n)
    (hm : (m:ℝ) * (t^3)^2 ≤ 33554432*(n:ℝ)^2)
    (hc : width t * N ≤ 8*(2*width t*m + n^2 + n*width t)) :
    (N:ℝ)*t^5 ≤ routeFactor*(n:ℝ)^2 := by
  obtain ⟨hmin,hmax⟩ := width_bounds ht
  have hb : (width t:ℝ) ≤ 2*t^6 :=
    hmax.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 5 ≤ 6))
      (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)
  have h₃ := mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hn (by norm_num))) (Nat.cast_nonneg n)
  have h₄ : (width t:ℝ)*N ≤ 8*(2*(width t:ℝ)*m+(n:ℝ)^2+(n:ℝ)*width t) := by
    exact_mod_cast hc
  unfold routeFactor
  linarith only [h₁,h₂,h₃,h₄,hm]

variable {A : Type} {C P T : Type*}
variable {s : Sweep.Lines A} {S : Finset C} {g : PoleTable C P T}
variable {center : C → Point} {code : T → A × Point} {pole : P → Point}

/-- The whole-configuration tickets with sufficiently many incident labels.
    Subsets with no physical entries are allowed. -/
def eligible (s : Sweep.Lines A) (g : PoleTable C P T) (code : T → A × Point)
    (r : ℝ) : Finset T := g.tickets.filter (fun u => r ≤ axisSize s code u)

namespace Physical
variable (h : Physical s S g center code pole)
include h

def rich (r : ℝ) : s.RichTickets (eligible s g code r) r where
  code := code
  inj := fun _ hx _ hy => h.code_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  incident _ hu := h.on_ticket _ (mem_filter.mp hu).1
  rich _ hu := (mem_filter.mp hu).2

theorem allowed {U : Finset C} (hu : U ⊆ S) {r : ℝ}
    (hr : ∀ x ∈ U, r ≤ shortest s g code x) :
    ∀ x ∈ U, ∀ u, Uses g x u → u ∈ eligible s g code r := by
  intro x hx u huse
  exact mem_filter.mpr ⟨h.present x (hu hx) u huse,
    (hr x hx).trans (h.smallest x (hu hx) u huse)⟩

variable [DecidableEq P]

theorem restricted {U : Finset C} (hu : U ⊆ S) {r L : ℝ}
    (hr : ∀ x ∈ U, r ≤ shortest s g code x) (hl : ∀ x ∈ U, shortest s g code x ≤ L) :
    (g.restrict (eligible s g code r)).Valid U L := by
  have avail := h.allowed hu hr
  exact PoleTable.valid_restrict (h.valid hu hl) (Subset.refl U) _
    (fun x hx => avail x hx _ (.inl rfl)) (fun x hx => avail x hx _ (.inr (.inl rfl)))
    (fun x hx => avail x hx _ (.inr (.inr rfl)))

theorem thin_routing (route : Routing S g s.labels.card) {H : ℝ} (hh : 2 ≤ H) (j : ℕ)
    (hne : (thin S (shortest s g code) s.labels.card H j).Nonempty) :
    ∃ (q : Timeline T) (e : Timeline.Events C) (g' : PoleTable C P T),
      SmallLayer (thin S (shortest s g code) s.labels.card H j) q e g' 6
        s.labels.card routeFactor (scale H j) := by
  let t := scale H j
  let d := shortest s g code
  let U := thin S d s.labels.card H j
  let V := eligible s g code (t^3)
  have ht : 1 ≤ t := scale_ge_one (by linarith : 1 ≤ H) j
  have h₂ : 2 ≤ t^3 := by
    have z : scale H 0 ≤ t := by
      unfold t scale
      rw [pow_zero,mul_one]
      have h₀ : 0 ≤ H := by linarith
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have b := pow_le_pow_left₀ (zero_le_one.trans (scale_ge_one (by linarith : 1 ≤ H) 0)) z 3
    rw [first_scale (by linarith : 1 ≤ H)] at b
    exact hh.trans b
  have hu : U ⊆ S := filter_subset _ _
  have hr : ∀ x ∈ U, t^3 ≤ d x := fun _ hx => (mem_filter.mp hx).2.2.1
  have hl : ∀ x ∈ U, d x ≤ 8*t^3 := fun _ hx => (mem_filter.mp hx).2.2.2.le
  have hn : t^6 ≤ s.labels.card := by
    obtain ⟨x,hx⟩ := hne
    rw [show 6 = 3*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ t^3) (hr x hx) 2).trans
      (mem_filter.mp hx).2.1.le
  have hsq : (t^3)^2 ≤ s.labels.card := by rw [← pow_mul]; exact hn
  have hm : (V.card:ℝ)*(t^3)^2 ≤ 33554432*(s.labels.card:ℝ)^2 :=
    (h.rich _).small h₂ hsq
  obtain ⟨q,e,hs,he,hc⟩ := route U hu V (filter_subset _ _) (h.allowed hu hr)
    (width t) (Nat.succ_pos _)
  refine ⟨q,e,g.restrict V,hn,route_cost ht hn hm hc,hs,?_,h.restricted hu hr hl⟩
  exact ⟨he.first,he.second,he.third,he.readA,he.readB,he.readC⟩

theorem thick_table {M : ℝ} (hn : 4 ≤ s.labels.card)
    (hm : ∀ x ∈ S, shortest s g code x ≤ M) :
    ∃ big : PoleTable C P T, big.Valid (thick S (shortest s g code) s.labels.card) M ∧
      (big.tickets.card : ℝ) ≤ routeFactor * s.labels.card := by
  let r := Real.sqrt s.labels.card
  let V := eligible s g code r
  let U := thick S (shortest s g code) s.labels.card
  have hu : U ⊆ S := filter_subset _ _
  have hr : ∀ x ∈ U, r ≤ shortest s g code x := by
    intro x hx
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,(mem_filter.mp hx).2⟩
  have h₂ : 2 ≤ r := Real.le_sqrt_of_sq_le (by norm_num; exact hn)
  have hn' : (s.labels.card : ℝ) ≤ r^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le
  have hV : (V.card : ℝ) ≤ 33554432*s.labels.card := (h.rich r).large h₂ hn'
  have hsub : (g.restrict V).tickets ⊆ V := inter_subset_right
  refine ⟨g.restrict V,h.restricted hu hr (fun x hx => hm x (hu hx)),?_⟩
  apply ((Nat.cast_le.mpr (card_le_card hsub)).trans hV).trans
  exact mul_le_mul_of_nonneg_right (by norm_num [routeFactor]) (Nat.cast_nonneg _)

theorem full (route : Routing S g s.labels.card) {H M : ℝ} (hn : 4 ≤ s.labels.card)
    (hh : 2 ≤ H) (hm : 0 ≤ M)
    (hd : ∀ x ∈ S, H ≤ shortest s g code x) (hu : ∀ x ∈ S, shortest s g code x ≤ M) :
    (S.card:ℝ) ≤ Real.sqrt (M*(2*(routeFactor*s.labels.card))^3) +
      2*(depthFactor 6 * ((routeFactor+1)*(s.labels.card:ℝ)^2)) / H^((1:ℝ)/3) := by
  obtain ⟨big,hb,hw⟩ := h.thick_table hn hu
  exact global_bound _ _ _ (by linarith : 1 ≤ H) (by norm_num [routeFactor]) hm
    hd big hb hw (h.thin_routing route hh)

theorem bridge (route : Routing S g s.labels.card) {k M : ℕ} (hn : 4 ≤ s.labels.card)
    (hk : 2 ≤ k) (hm : k^2*M ≤ s.labels.card)
    (hd : ∀ x ∈ S, (k:ℝ)^3 ≤ shortest s g code x)
    (hu : ∀ x ∈ S, shortest s g code x ≤ M) :
    k*S.card ≤ 2*gpConstant 6 routeFactor * s.labels.card^2 := by
  have hh : (2:ℝ) ≤ (k:ℝ)^3 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact hk'.trans (le_self_pow₀ (by linarith) (by decide))
  exact bridge_numeric (by norm_num [routeFactor]) (by omega) hm
    (h.full route hn hh (Nat.cast_nonneg M) hd hu)

end Physical

#print axioms route_cost
#print axioms Physical.allowed
#print axioms Physical.restricted
#print axioms Physical.thin_routing
#print axioms Physical.thick_table
#print axioms Physical.full
#print axioms Physical.bridge
end
end OrchardAudit86.GP
