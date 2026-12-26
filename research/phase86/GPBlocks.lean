import research.phase86.GPSchedule
import Mathlib.Order.Interval.Finset.Nat

/-! Phase 8.6. Group events by the largest starting index of their pieces.
    One old active set and B fresh pieces cover a whole block, including
    blocks crossing a band boundary. No planar cutting is used here. -/
namespace OrchardAudit86.GP
open Finset
noncomputable section
variable {C P T : Type*} [DecidableEq P]

namespace PoleTable
variable [DecidableEq T] (g : PoleTable C P T)

def restrict (u : Finset T) : PoleTable C P T := {g with tickets := g.tickets ∩ u}

theorem restrict_edge (u : Finset T) (i j : P) (z : T × Bool) :
    z ∈ (g.restrict u).E i j ↔ z ∈ g.E i j ∧ z.1 ∈ u := by
  unfold E fibre oriented
  rw [mem_filter,mem_filter,mem_product,mem_product]
  simp only [restrict,mem_inter]
  tauto

variable {g} {S V : Finset C} {L : ℝ}

theorem valid_restrict (h : g.Valid S L) (sub : V ⊆ S) (u : Finset T)
    (ha : ∀ x ∈ V, (g.a x).1 ∈ u)
    (hb : ∀ x ∈ V, (g.b x).1 ∈ u)
    (hc : ∀ x ∈ V, (g.c x).1 ∈ u) : (g.restrict u).Valid V L where
  endpoints _ he := h.endpoints _ (mem_product.mpr
    ⟨(mem_inter.mp (mem_product.mp he).1).1,(mem_product.mp he).2⟩)
  vertices x hx := h.vertices x (sub hx)
  first x hx := (g.restrict_edge _ _ _ _).mpr ⟨h.first x (sub hx),ha x hx⟩
  second x hx := (g.restrict_edge _ _ _ _).mpr ⟨h.second x (sub hx),hb x hx⟩
  third x hx := (g.restrict_edge _ _ _ _).mpr ⟨h.third x (sub hx),hc x hx⟩
  short x hx := by
    apply le_trans _ (h.short x (sub hx))
    exact Nat.cast_le.mpr (card_le_card (fun z hz => ((g.restrict_edge _ _ _ z).mp hz).1))
  unique x hx y hy := h.unique x (sub hx) y (sub hy)

end PoleTable

namespace Timeline
variable (q : Timeline T)

def window (B j : ℕ) : Finset ℕ :=
  q.active (q.band (j*B)) (q.lo (j*B)) ∪ Ico (j*B) (j*B+B)

variable {q} {B D : ℕ}

theorem window_card (hs : q.Sorted B D) (j : ℕ) :
    (q.window B j).card ≤ (D+1)*B := by
  unfold window
  apply le_trans (card_union_le _ _)
  rw [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_right (hs.depth _ _) _

theorem window_mem (hs : q.Sorted B D) (hB : 0 < B) {b t m i : ℕ}
    (hm : m ∈ q.active b t) (hi : i ∈ q.active b t) (hle : i ≤ m) :
    i ∈ q.window B (m/B) := by
  obtain ⟨hm',hmb,hml,_⟩ := mem_filter.mp hm
  obtain ⟨hi',hib,hil,hih⟩ := mem_filter.mp hi
  have hmn := mem_range.mp hm'
  have hlm := Nat.div_mul_le_self m B
  have hln := hlm.trans_lt hmn
  unfold window
  apply mem_union.mpr
  by_cases hl : m/B*B ≤ i
  · exact .inr (mem_Ico.mpr ⟨hl,hle.trans_lt (Nat.lt_div_mul_add hB)⟩)
  · have hil' := le_of_not_ge hl
    have h₁ := hs.bands _ _ hil' hln
    have h₂ := hs.bands _ _ hlm hmn
    have same : q.band i = q.band (m/B*B) := le_antisymm h₁
      (h₂.trans (hmb.trans hib.symm).le)
    have t₁ := hs.starts _ _ hil' hln same
    have t₂ := hs.starts _ _ hlm hmn (same.symm.trans (hib.trans hmb.symm))
    exact .inl (mem_filter.mpr ⟨hi',same,t₁,(t₂.trans hml).trans hih⟩)

def Events.owner (e : Events C) (x : C) := max (e.a x) (max (e.b x) (e.c x))

variable {g : PoleTable C P T} {S : Finset C} {e : Events C} {L : ℝ}

omit [DecidableEq P] in
theorem owner_active (he : q.Realizes e g S) (x : C) (hx : x ∈ S) :
    e.owner x ∈ q.active (q.band (e.a x)) (e.time x) := by
  have join (i j : ℕ) {u : Finset ℕ} (hi : i ∈ u) (hj : j ∈ u) : max i j ∈ u := by
    rcases le_total i j with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact join _ _ (he.first x hx) (join _ _ (he.second x hx) (he.third x hx))

theorem block_sq (hs : q.Sorted B D) (hB : 0 < B)
    (he : q.Realizes e g S) (hv : g.Valid S L) (hL : 0 ≤ L) (j : ℕ) :
    ((fibre S (fun x => e.owner x / B) j).card : ℝ)^2 ≤
      L * (2 * ((D : ℝ)+1)*B)^3 := by
  classical
  let V := fibre S (fun x => e.owner x / B) j
  let u := (q.window B j).image q.ticket
  have ready (x : C) (hx : x ∈ V) (i : ℕ)
      (hi : i ∈ q.active (q.band (e.a x)) (e.time x)) (hle : i ≤ e.owner x) :
      q.ticket i ∈ u := by
    obtain ⟨hx',hj⟩ := mem_filter.mp hx
    have h := window_mem hs hB (owner_active he x hx') hi hle
    change e.owner x / B = j at hj
    rw [hj] at h
    exact mem_image_of_mem q.ticket h
  have hw : (g.restrict u).Valid V L := by
    apply PoleTable.valid_restrict hv (filter_subset _ _) u
    · intro x hx
      have hx' := (mem_filter.mp hx).1
      rw [← he.readA x hx']
      exact ready x hx _ (he.first x hx') (le_max_left _ _)
    · intro x hx
      have hx' := (mem_filter.mp hx).1
      rw [← he.readB x hx']
      exact ready x hx _ (he.second x hx') ((le_max_left _ _).trans (le_max_right _ _))
    · intro x hx
      have hx' := (mem_filter.mp hx).1
      rw [← he.readC x hx']
      exact ready x hx _ (he.third x hx') ((le_max_right _ _).trans (le_max_right _ _))
  have hsize : (g.restrict u).tickets.card ≤ (D+1)*B :=
    (card_le_card (inter_subset_right (s₁ := g.tickets) (s₂ := u))).trans
      (card_image_le.trans (window_card hs j))
  refine (PoleTable.local_sq hw hL).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ 3) hL)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact_mod_cast hsize

theorem schedule_bound (hs : q.Sorted B D) (hB : 0 < B)
    (he : q.Realizes e g S) (hv : g.Valid S L) (hL : 0 ≤ L) :
    (S.card : ℝ) ≤ ((q.N / B + 1 : ℕ) : ℝ) *
      Real.sqrt (L * (2 * ((D : ℝ)+1)*B)^3) := by
  have hz (x : C) (hx : x ∈ S) : e.owner x / B ∈ range (q.N/B+1) := by
    apply mem_range.mpr
    have ha := mem_range.mp (mem_filter.mp (owner_active he x hx)).1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.le)
  rw [← fibre_total S (fun x => e.owner x / B) _ hz]
  apply le_trans (sum_le_sum (s := range (q.N/B+1)) (fun j _ =>
    Real.le_sqrt_of_sq_le (block_sq hs hB he hv hL j)))
  simp

end Timeline

#print axioms PoleTable.restrict_edge
#print axioms PoleTable.valid_restrict
#print axioms Timeline.window_card
#print axioms Timeline.window_mem
#print axioms Timeline.owner_active
#print axioms Timeline.block_sq
#print axioms Timeline.schedule_bound

end
end OrchardAudit86.GP
