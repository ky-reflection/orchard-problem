import Orchard.ClipAccount

/-!
# The first contact controls every crossing on the same strip

Each side has one entry type shared by all columns. The first
neighbour of the pivot is a row point and cannot be a partner,
so both gaps have length at least two.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open Clip

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p : Point}
  {κ : G} {g : Point → G} {d : Run} {i j a b k l : ℕ}

def EntryBound (W : Finset Point) (p : Point) (d : Run) (g : Point → G) (x : Entry) (k : ℕ) :=
  ∀ ⦃i j⦄, i+j+1 = d.m → ∀ ⦃a b⦄,
    Reach (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a →
    Reach (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) b →
    Fits x k i j a b

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem gap_two (hg : Gap d W p g k) : 2 ≤ k := by
  by_contra! hn
  have := hg.positive
  have he : g p + k • d.delta p g = g d.v := by
    have he := h.flip_delta
    change g p - g d.v = -d.delta p g at he
    rw [show k=1 by omega,one_smul,← sub_neg_eq_add,← he]
    abel
  apply hg.outside
  rw [he]
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ h.down,?_⟩
  intro h'
  obtain ⟨y,hy,hy'⟩ := mem_image.mp h'
  have hh := h.model.inj (h.partners_sub hy) h.down hy'
  subst y
  exact disjoint_left.mp h.valid.row_disjoint hy (by simp [Run.rows])

theorem entry (hg : Gap d W p g k) : ∃ x, EntryBound W p d g x k := by
  rcases h.gap_end hg with he|he|he
  · exact ⟨.outside,fun _ _ _ _ _ ha hb => ⟨ha.misses he,hb.misses he⟩⟩
  · refine ⟨.first,?_⟩
    intro i j hij a b ha hb
    have hi : g p + (k+i) • d.delta p g = g (d.q i) := by
      have hh := h.first_translate (i := 0) (t := i) (by omega)
      rwa [zero_add,← he,add_assoc,← add_smul,eq_comm] at hh
    exact ⟨ha.before hi,hb.before_double hi⟩
  refine ⟨.last,?_⟩
  intro i j hij a b ha hb
  have hi : g p + (k+j) • d.delta p g = g (d.r i) := by
    have hh := h.second_translate (i := i) (t := j) (by omega)
    rw [show i+j=d.m-1 by omega,← he] at hh
    rw [add_smul,← add_assoc]
    exact eq_sub_iff_add_eq.mp hh
  exact ⟨ha.before_double hi,hb.before hi⟩

theorem clipped_pair {x y : Entry} {u : ℕ}
    (ha : Width (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a)
    (hb : Width (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) b)
    (hxy : EntryBound W p d g x k) (hyx : EntryBound W p d.flip g y l)
    (hg : Gap d W p g k) (hg' : Gap d.flip W p g l)
    (hu : k+l ≤ u+1) (hm : u < d.m) (hi : i+j+1 = d.m) (T B : ℕ) :
    clipValue T B a + clipValue T B b ≤ account x y d.m u T B i j := by
  obtain ⟨c,c',hc,hc',he⟩ := ha.extent
  obtain ⟨f,f',hf,hf',he'⟩ := hb.extent
  rw [← h.flip_delta] at hc' hf'
  exact estimate (hxy hi hc hf) (hyx hi hf' hc') (h.gap_two hg)
    (h.flip.gap_two hg') hu hm hi he he'

theorem sum_local (hs : Spans S) (f : Point → ℕ)
    (he : ∀ x ∈ d.partners, ReturnAt S W p x d (f x))
    (T B u : ℕ) (ha : (d.unused W g).card ≤ u) (hu : u < d.m) :
    ∑ x ∈ d.partners, clipValue T B (f x) ≤ clipLocal d.m u T B := by
  have hc := ha.trans_lt hu
  obtain ⟨k,_,hk⟩ := h.gap_exists hc
  have hflip : (d.flip.unused W g).card < d.flip.m := by rwa [Run.flip_unused]
  obtain ⟨l,_,hl⟩ := h.flip.gap_exists hflip
  have hkl := h.gap_sum hc hk hl
  obtain ⟨x,hx⟩ := h.entry hk
  obtain ⟨y,hy⟩ := h.flip.entry hl
  rw [h.valid.sum_partners (fun x => clipValue T B (f x))]
  apply le_trans _ (sum_account x y d.m u T B)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  exact h.clipped_pair (h.return_width hs hi (he _ (Run.q_mem hi)))
    (h.return_width_right hs hi (he _ (Run.r_mem hi))) hx hy hk hl (by omega) hu (by omega) T B

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.gap_two
#print axioms Orchard.RealRows.Labelled.entry
#print axioms Orchard.RealRows.Labelled.sum_local
