import research.phase86.GPSchedule
import Orchard.WiringEnumeration
import Mathlib.Order.Interval.Finset.Nat

/- A rank sweep replaces geometric cutting. Sort intervals by band and
time only after deduplicating the pieces. -/
noncomputable section
namespace OrchardAudit86.Sweep
open Finset Orchard.Wiring
open GP
open scoped Classical

structure Cover (I : Type) (T : Type*) where
  pieces : Finset I
  band : I → ℕ
  lo : I → ℕ
  hi : I → ℕ
  ticket : I → T

namespace Cover
variable {I : Type} {T : Type*} (w : Cover I T)

def active (b t : ℕ) : Finset I :=
  w.pieces.filter fun i => w.band i = b ∧ w.lo i ≤ t ∧ t ≤ w.hi i

def combined (i : I) := w.band i * (w.pieces.sup w.lo + 1) + w.lo i

theorem combined_mono {i j : I} (_hi : i ∈ w.pieces) (hj : j ∈ w.pieces)
    (h : w.combined i ≤ w.combined j) :
    w.band i ≤ w.band j ∧ (w.band i = w.band j → w.lo i ≤ w.lo j) := by
  unfold combined at h
  have e := le_sup (f := w.lo) hj
  constructor
  · by_contra! a
    have b := Nat.mul_le_mul_right (w.pieces.sup w.lo + 1)
      (show w.band j + 1 ≤ w.band i from a)
    rw [Nat.add_mul,one_mul] at b
    omega
  · intro c
    rw [c] at h
    omega

theorem sorted_index [Nonempty I] :
    ∃ f : ℕ → I, Set.InjOn f ↑(range w.pieces.card) ∧
      (∀ i < w.pieces.card, f i ∈ w.pieces) ∧
      (∀ x ∈ w.pieces, ∃ i < w.pieces.card, f i = x) ∧
      ∀ i j : ℕ, i ≤ j → j < w.pieces.card →
        w.band (f i) ≤ w.band (f j) ∧
        (w.band (f i) = w.band (f j) → w.lo (f i) ≤ w.lo (f j)) := by
  by_cases h : w.pieces.Nonempty
  · let Y : I → ℝ := fun x =>
      if h : x ∈ w.pieces then ((w.pieces.equivFin ⟨x,h⟩).val : ℝ) else 0
    have sep : Separates w.pieces (fun x => (w.combined x : ℝ)) Y := by
      intro x hx y hy _ eq
      simp only [Y,dite_eq_left hx,dite_eq_left hy] at eq
      have e : (w.pieces.equivFin ⟨x,hx⟩).val = (w.pieces.equivFin ⟨y,hy⟩).val := by
        exact_mod_cast eq
      exact congrArg Subtype.val (w.pieces.equivFin.injective (Fin.ext e))
    obtain ⟨f,hf⟩ := sep.indexed h
    refine ⟨f, ?_, hf.inside,hf.onto,?_⟩
    · exact fun _ a _ b e => hf.inject (mem_range.mp a) (mem_range.mp b) e
    · intro i j hij hj
      have hi := hij.trans_lt hj
      refine w.combined_mono (hf.inside i hi) (hf.inside j hj) ?_
      rcases hij.eq_or_lt with e|e
      · exact e ▸ le_rfl
      have p := (hf.order i hi j hj).mpr e
      have r : (w.combined (f i) : ℝ) ≤ w.combined (f j) :=
        p.elim le_of_lt (fun h => h.1.le)
      exact_mod_cast r
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨fun _ => i,?_⟩
    simp [not_nonempty_iff_eq_empty.mp h]

theorem timeline [Nonempty I] {B D : ℕ} (d : ∀ b t, (w.active b t).card ≤ D*B) :
    ∃ (q : GP.Timeline T) (code : I → ℕ), q.N = w.pieces.card ∧ q.Sorted B D ∧
      ∀ i ∈ w.pieces, code i < q.N ∧ q.ticket (code i) = w.ticket i ∧
        q.band (code i) = w.band i ∧ q.lo (code i) = w.lo i ∧ q.hi (code i) = w.hi i := by
  obtain ⟨f,inj,inside,onto,order⟩ := w.sorted_index
  let q : GP.Timeline T :=
    ⟨w.pieces.card, w.band ∘ f, w.lo ∘ f, w.hi ∘ f, w.ticket ∘ f⟩
  have exists_code (i : I) : ∃ k, i ∈ w.pieces → k < w.pieces.card ∧ f k = i := by
    by_cases h : i ∈ w.pieces
    · obtain ⟨k,hk,e⟩ := onto i h
      exact ⟨k,fun _ => ⟨hk,e⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose code hc using exists_code
  refine ⟨q, code, rfl, ⟨fun i j a b => (order i j a b).1,
    fun i j a b => (order i j a b).2, ?_⟩, ?_⟩
  · intro b t
    refine le_trans ?_ (d b t)
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨mem,rest⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨inside i (mem_range.mp mem),rest⟩
    · exact fun _ hi _ hj => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  · intro i hi
    obtain ⟨hk,he⟩ := hc i hi
    simp [q,he,hk]

end Cover
#print axioms Cover.combined_mono
#print axioms Cover.sorted_index
#print axioms Cover.timeline
end OrchardAudit86.Sweep
