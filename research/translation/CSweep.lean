import research.translation.CIntervals

/-! The events are sorted by rank band, then by sweep time. A track can
have several tags as the sweep runs. Within a tag it can move by at most
one band. We only use interval convexity inside a single event band. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC

structure Sweep (F : Finset (Finset Point)) (q : ℕ) where
  tracks : Finset ℕ
  count : tracks.card ≤ q^991
  label : ℕ → Finset Point
  valid : ∀ c ∈ tracks, label c ∈ F
  event : ℕ → Point
  band : ℕ → ℕ
  lane : ℕ → ℕ → ℕ
  tag : ℕ → ℕ → ℕ
  tags : ∀ c ∈ tracks, ∀ i < q^1002, tag c i < q^481
  occupancy : ∀ t b, (tracks.filter fun c => lane c t = b).card ≤ q^510
  motion : ∀ c ∈ tracks, ∀ i < q^1002, ∀ j < q^1002, tag c i = tag c j →
    lane c i ≤ lane c j + 1
  ordered : ∀ c ∈ tracks, ∀ i t j, i ≤ t → t ≤ j → j < q^1002 →
    band i = band j → tag c i = tag c j → band i = band t ∧ tag c i = tag c t
  covers : ∀ X ∈ F, ∀ p ∈ X, ∃ c ∈ tracks, label c = X ∧
    ∃ t < q^1002, event t = p ∧ lane c t = band t

namespace Sweep
variable {F : Finset (Finset Point)} {q : ℕ} (w : Sweep F q)

def slots (e : Piece) := (range (q^1002)).filter fun i =>
  w.tag e.1 i = e.2.1 ∧ w.band i % 2 = e.2.2 ∧ w.lane e.1 i = w.band i

def pieces := (w.tracks ×ˢ (range (q^481) ×ˢ range 2)).filter fun e => (w.slots e).Nonempty

def start (e : Piece) := if h : (w.slots e).Nonempty then (w.slots e).min' h else 0
def stop (e : Piece) := if h : (w.slots e).Nonempty then (w.slots e).max' h else 0

def active (t : ℕ) := w.pieces.filter fun e => w.start e ≤ t ∧ t ≤ w.stop e

theorem during {t : ℕ} {e : Piece} (he : e ∈ w.active t) :
    e.1 ∈ w.tracks ∧ w.tag e.1 t = e.2.1 ∧ w.band t % 2 = e.2.2 ∧
    w.lane e.1 t ≤ w.band t + 1 ∧ w.band t ≤ w.lane e.1 t + 1 := by
  obtain ⟨h,ha,hb⟩ := mem_filter.mp he
  obtain ⟨h,hn⟩ := mem_filter.mp h
  have hc := (mem_product.mp h).1
  have hi : w.start e ∈ w.slots e := by rw [start,dite_eq_left hn]; exact min'_mem _ _
  have hj : w.stop e ∈ w.slots e := by rw [stop,dite_eq_left hn]; exact max'_mem _ _
  obtain ⟨hi,hti,hbi,hli⟩ := mem_filter.mp hi
  obtain ⟨hj,htj,hbj,hlj⟩ := mem_filter.mp hj
  have ai := mem_range.mp hi
  have aj := mem_range.mp hj
  have et := hti.trans htj.symm
  have s := w.motion _ hc _ ai _ aj et
  have r := w.motion _ hc _ aj _ ai et.symm
  rw [hli,hlj] at s r
  have eb : w.band (w.start e) = w.band (w.stop e) := by omega
  obtain ⟨bt,tt⟩ := w.ordered _ hc _ t _ ha hb aj eb et
  have ht := hb.trans_lt aj
  have f := w.motion _ hc _ ai _ ht tt
  have g := w.motion _ hc _ ht _ ai tt.symm
  rw [hli,bt] at f g
  exact ⟨hc,tt.symm.trans hti,bt ▸ hbi,g,f⟩

theorem depth (hq : 3 ≤ q) (t : ℕ) : (w.active t).card ≤ q^511 := by
  let C := fun b => w.tracks.filter fun c => w.lane c t = b
  let b := w.band t
  have sub : Set.MapsTo (fun a : Piece => a.1) ↑(w.active t) (↑(C (b-1) ∪ C b ∪ C (b+1)) : Set ℕ) := by
    intro e he
    obtain ⟨hc,_,_,hl,hr⟩ := w.during he
    simp only [mem_coe,mem_union,C,mem_filter,b,hc,true_and]
    omega
  have inj : Set.InjOn (fun e : Piece => e.1) (↑(w.active t) : Set Piece) := by
    rintro ⟨a,i,j⟩ he ⟨c,k,l⟩ hf eq
    obtain ⟨_,h1,h2,_⟩ := w.during he
    obtain ⟨_,h3,h4,_⟩ := w.during hf
    change a = c at eq
    subst c
    exact Prod.ext rfl (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  apply (card_le_card_of_injOn _ sub inj).trans
  have hu := card_union_le (C (b-1) ∪ C b) (C (b+1))
  have hv := card_union_le (C (b-1)) (C b)
  have cost (a) : (C a).card ≤ q^510 := w.occupancy t a
  have hf := Nat.mul_le_mul_right (q^510) hq
  rw [← pow_succ'] at hf
  change 3*q^510 ≤ q^511 at hf
  have := cost (b-1)
  have := cost b
  have := cost (b+1)
  omega

def schedule (hq : 3 ≤ q) : Schedule F q where
  event := w.event
  pieces := w.pieces
  label e := w.label e.1
  start := w.start
  stop := w.stop
  valid e he := w.valid _ (mem_product.mp (mem_filter.mp he).1).1
  size := by
    apply (card_filter_le _ _).trans
    rw [card_product,card_product,card_range,card_range]
    apply (Nat.mul_le_mul w.count (Nat.mul_le_mul_left _ (show 2 ≤ q by omega))).trans
    rw [← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  depth := w.depth hq
  covers := by
    intro X hx p hp
    obtain ⟨c,hc,hl,t,ht,he,hb⟩ := w.covers X hx p hp
    let e : Piece := (c,w.tag c t,w.band t % 2)
    have hs : t ∈ w.slots e := mem_filter.mpr ⟨mem_range.mpr ht,rfl,rfl,hb⟩
    have hn : (w.slots e).Nonempty := ⟨t,hs⟩
    have hmem : e ∈ w.pieces := mem_filter.mpr ⟨mem_product.mpr ⟨hc,mem_product.mpr
      ⟨mem_range.mpr (w.tags c hc t ht),mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2))⟩⟩,hn⟩
    refine ⟨e,hmem,hl,t,ht,he,?_⟩
    rw [start,stop,dite_eq_left hn,dite_eq_left hn]
    exact ⟨min'_le _ _ hs,le_max' _ _ hs⟩
end Sweep

def SweepGoal : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (S : Finset Point) (F : Finset (Finset Point)),
    S.card ≤ q^1001 → F.card = q^990 →
    (∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503) → Nonempty (Sweep F q)

theorem incidence_of_sweep (h : SweepGoal) : IncidenceGoal := by
  apply incidence_of_schedule
  obtain ⟨q₀,hg⟩ := h
  refine ⟨max 3 q₀,?_⟩
  intro q hq S F hs hf hw
  obtain ⟨w⟩ := hg q (by omega) S F hs hf hw
  exact ⟨w.schedule (by omega)⟩

theorem conditional_via_sweep (conics : ConicGoal) (sweep : SweepGoal)
    (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_C conics (incidence_of_sweep sweep) pencils grids

#print axioms Sweep.schedule
#print axioms conditional_via_sweep
end Orchard.RealRows.TheoremC
