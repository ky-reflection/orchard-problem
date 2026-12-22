import Orchard.ArcMixed
import Orchard.ArcSeparate
import Orchard.ClipLocal

/-!
# Pairing the two reciprocal rays at each column

The profile carries the same increment on both strings. Changing
the order of the strings negates this increment and exchanges the
two extents.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {S W : Finset Point} {p : Point} {κ : G} {g : Point → G} {f : Point → ℕ}
  {d : Run} {i j k l u n r m A T B : ℕ}

theorem ArcWidth.missing_both (hn : ArcWidth X P Q R δ n)
    (hx : P+k • δ ∉ X) (hy : P+l • (-δ) ∉ X) (hs : k+l ≤ u+1) : n ≤ u := by
  by_cases hz : n = 0
  · omega
  obtain ⟨a,b,ha,hb,hc⟩ := hn hz
  have := ha.misses hx
  have := hb.misses hy
  omega

theorem arc_missing_pair (hn : ArcWidth X P Q R δ n) (hr : ArcWidth X P R Q δ r)
    (hx : P+(k+i) • δ = Q) (hy : P+l • (-δ) ∉ X)
    (hk : 2 ≤ k) (hs : k+l ≤ u+1) :
    clipValue T B n + clipValue T B r ≤ clipOutside u T B i := by
  have h₁ : n ≤ i+u := by
    by_cases hz : n = 0
    · omega
    obtain ⟨a,b,ha,hb,hc⟩ := hn hz
    have := ha.before hx
    have := hb.misses hy
    omega
  have h₂ : r ≤ (i+2*u-1)/2 := by
    by_cases hz : r = 0
    · omega
    obtain ⟨a,b,ha,hb,hc⟩ := hr hz
    have := ha.before_double hx
    have := hb.misses hy
    omega
  unfold clipOutside clipValue
  omega

def ArcProfile (W : Finset Point) (p : Point) (d : Run) (g : Point → G) (f : Point → ℕ) : Prop :=
  ∀ i, i < d.m →
    ArcWidth (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) (f (d.q i)) ∧
    ArcWidth (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) (f (d.r i))

def arcBill (d : Run) (f : Point → ℕ) (T B : ℕ) :=
  ∑ x ∈ d.partners, clipValue T B (f x)

@[simp] theorem arcBill_flip (d : Run) (f : Point → ℕ) (T B : ℕ) :
    arcBill d.flip f T B = arcBill d f T B := by rw [arcBill,Run.partners_flip,arcBill]

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem free_step : FreeStep (d.delta p g) d.m := by
  intro i hi hu he
  have := h.translate_inj hu (j := 0) (by omega) (by rw [he,zero_smul])
  omega

theorem profile_flip (hw : ArcProfile W p d g f) : ArcProfile W p d.flip g f := by
  intro i hi
  rw [h.flip_delta]
  exact ⟨(hw i hi).2.neg,(hw i hi).1.neg⟩

theorem mixed_bill (hw : ArcProfile W p d g f) (h₁ : Gap d W p g k)
    (h₂ : Gap d.flip W p g l) (hx : g p+k • d.delta p g = g (d.q 0))
    (hy : g p+l • d.flip.delta p g = g (d.flip.r (d.flip.m-1)))
    (ha : W.card ≤ A) (hu : 2*d.m+u = A) (hm : u < d.m) (hs : k+l ≤ u+1) :
    arcBill d f T B ≤ arcMixed A d.m u T B := by
  have hk := h.gap_two h₁
  have hl := h.flip.gap_two h₂
  rw [arcBill,h.valid.sum_partners]
  apply le_trans _ (arc_mixed_sum (show 4 ≤ k+l by omega) hu)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  let j := d.m-1-i
  have hij : i+j+1=d.m := by dsimp [j]; omega
  have hc := h.first_contact h₁ hx hi hi
  have hd := h.flip.last_contact h₂ hy hij hi
  rw [h.flip_delta] at hd
  refine arc_mixed_pair (hw i hi).1 (hw i hi).2 hc.1 hd.1 hc.2 hd.2 ?_ ?_
    h.free_step hij (by rwa [h.model.card_labels]) hu hm hk hl hs
  · intro t ht
    have he := h.second_translate (i := i-t) (t := t) (by omega)
    rw [Nat.sub_add_cancel ht] at he
    rw [he,sub_add_cancel]
    exact mem_image_of_mem _ (h.second (by omega))
  intro t ht
  rw [smul_neg,← sub_eq_add_neg,← h.second_translate (i := i) (t := t) (by omega)]
  exact mem_image_of_mem _ (h.second (by omega))

theorem separate_bill (hw : ArcProfile W p d g f)
    (h₁ : Gap d W p g k) (h₂ : Gap d.flip W p g l)
    (hx : g p+k • d.delta p g = g (d.q 0))
    (hy : g p+l • d.flip.delta p g = g (d.flip.q 0))
    (ha : W.card ≤ A) (hu : 2*d.m+u = A) (hs : k+l ≤ u+1) :
    arcBill d f T B ≤ arcSplit A u T B := by
  have hk := h.gap_two h₁
  have hl := h.flip.gap_two h₂
  rw [arcBill,h.valid.sum_partners]
  apply le_trans _ (arc_separate_sum hs hu)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hc := h.first_contact h₁ hx hi hi
  have hd := h.flip.first_contact h₂ hy hi hi
  rw [h.flip_delta] at hd
  rw [show k+l+2*i=k+i+(l+i) by omega]
  exact arc_separate_pair (hw i hi).1 (hw i hi).2 hc.1 hd.1 hc.2 hd.2
    (by rwa [h.model.card_labels]) (by omega) (by omega) (by omega) (by omega)

theorem separate_reverse_bill (hw : ArcProfile W p d g f)
    (h₁ : Gap d W p g k) (h₂ : Gap d.flip W p g l)
    (hx : g p+k • d.delta p g = g (d.r (d.m-1)))
    (hy : g p+l • d.flip.delta p g = g (d.flip.r (d.flip.m-1)))
    (ha : W.card ≤ A) (hu : 2*d.m+u = A) (hs : k+l ≤ u+1) :
    arcBill d f T B ≤ arcSplit A u T B := by
  have hk := h.gap_two h₁
  have hl := h.flip.gap_two h₂
  rw [arcBill,h.valid.sum_partners]
  apply le_trans _ (arc_separate_reverse hs hu)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  let j := d.m-1-i
  have hij : i+j+1=d.m := by dsimp [j]; omega
  have hc := h.last_contact h₁ hx hij hi
  have hd := h.flip.last_contact h₂ hy hij hi
  rw [h.flip_delta] at hd
  rw [add_comm,show k+l+2*(d.m-1-i)=k+j+(l+j) by dsimp [j]; omega]
  exact arc_separate_pair (hw i hi).2 (hw i hi).1 hc.1 hd.1 hc.2 hd.2
    (by rwa [h.model.card_labels]) (by omega) (by omega) (by omega) (by omega)

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.mixed_bill
#print axioms Orchard.RealRows.Labelled.separate_bill
#print axioms Orchard.RealRows.Labelled.separate_reverse_bill
