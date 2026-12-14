import Orchard.PencilCrossings
import Orchard.PencilLinks

/-!
# At most three occupied intervals of the pencil

Cut a link when the discriminant is nonpositive somewhere in its
open interior. Three cuts would give three separating samples.
Regularity of the marks supplies a positive sample between cuts
and on both sides of the entire sequence.
-/

noncomputable section
open scoped Classical
open Filter Topology Polynomial

namespace Orchard

def GoodCut (q : Polynomial ℝ) : Prop := q.coeff 6 ≤ 0 ∨ ∀ t, 0 < q.eval t

def pencilGaps (q : Polynomial ℝ) (T : Finset ℝ) :=
  (pencilLinks T).filter fun e => ∀ t ∈ Set.Ioo e.1 e.2, 0 < q.eval t

variable {q : Polynomial ℝ} {T : Finset ℝ} {e : ℝ × ℝ} {t : ℝ}

@[simp] theorem mem_pencilGaps :
    e ∈ pencilGaps q T ↔ e ∈ pencilLinks T ∧ ∀ t ∈ Set.Ioo e.1 e.2, 0 < q.eval t :=
  Finset.mem_filter

namespace pencilGaps

theorem subset (q : Polynomial ℝ) (T : Finset ℝ) : pencilGaps q T ⊆ pencilLinks T :=
  Finset.filter_subset _ _

theorem positive (h : ∀ t ∈ T, RegularMark q t)
    (ha : t ∈ (pencilGaps q T).image Prod.fst) (hb : t ∈ (pencilGaps q T).image Prod.snd) :
    0 < q.eval t := by
  obtain ⟨e,he,he'⟩ := Finset.mem_image.mp ha
  obtain ⟨f,hf,hf'⟩ := Finset.mem_image.mp hb
  obtain ⟨he,he₁⟩ := mem_pencilGaps.mp he
  obtain ⟨hf,hf₁⟩ := mem_pencilGaps.mp hf
  obtain ⟨he,_,he₂,_⟩ := mem_pencilLinks.mp he
  obtain ⟨_,_,hf₂,_⟩ := mem_pencilLinks.mp hf
  rw [he'] at he he₁ he₂
  rw [hf'] at hf₁ hf₂
  rcases (h t he).1.eq_or_lt with hz | hp
  · obtain ⟨u,hu,hi⟩ := ((h t he).negative hz.symm |>.and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhds hf₂ he₂))).exists
    rcases lt_trichotomy u t with hl|rfl|hl
    · exact (hu.not_ge (hf₁ u ⟨hi.1,hl⟩).le).elim
    · exact (hu.not_ge hz.le).elim
    exact (hu.not_ge (he₁ u ⟨hl,hi.2⟩).le).elim
  exact hp

theorem witness (he : e ∈ pencilLinks T \ pencilGaps q T) :
    ∃ u ∈ Set.Ioo e.1 e.2, q.eval u ≤ 0 := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  by_contra! h
  exact hn (mem_pencilGaps.mpr ⟨he,h⟩)

theorem breaks (h : ∀ t ∈ T, RegularMark q t) (hd : q.natDegree ≤ 6) (hc : GoodCut q) :
    (pencilLinks T \ pencilGaps q T).card ≤ 2 := by
  by_contra! hcard
  obtain ⟨e,he,f,hf,g,hg,h₁,h₂⟩ := pencilLinks.three_ordered
    (T := T) Finset.sdiff_subset hcard
  obtain ⟨r,hr,hr'⟩ := witness he
  obtain ⟨s,hs,hs'⟩ := witness hf
  obtain ⟨t,ht,ht'⟩ := witness hg
  rcases hc with hc|hc
  · have ha := (mem_pencilLinks.mp (Finset.mem_sdiff.mp he).1).1
    have hb := (mem_pencilLinks.mp (Finset.mem_sdiff.mp hf).1).1
    have hd' := (mem_pencilLinks.mp (Finset.mem_sdiff.mp hg).1).1
    have he' := (mem_pencilLinks.mp (Finset.mem_sdiff.mp hg).1).2.1
    obtain ⟨x,hx,hxr⟩ := ((h _ ha).positive.and_eventually
      (eventually_mem_set.mpr (Iio_mem_nhds hr.1))).exists
    obtain ⟨y,hy,hys⟩ := ((h _ hb).positive.and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhds (hr.2.trans_le h₁) hs.1))).exists
    obtain ⟨z,hz,hzt⟩ := ((h _ hd').positive.and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhds (hs.2.trans_le h₂) ht.1))).exists
    obtain ⟨w,hw,hwt⟩ := ((h _ he').positive.and_eventually
      (eventually_mem_set.mpr (Ioi_mem_nhds ht.2))).exists
    exact PencilCrossings.separated hd hc hxr hys.1 hys.2 hzt.1 hzt.2 hwt
      hx hy hz hw hr' hs' ht'
  exact hr'.not_gt (hc _)

theorem interval_count (h : ∀ t ∈ T, RegularMark q t) (hd : q.natDegree ≤ 6)
    (hc : GoodCut q) : (pencilGaps q T).card ≤ T.card ∧ T.card ≤ (pencilGaps q T).card+3 := by
  rcases T.eq_empty_or_nonempty with rfl|hT
  · simp [pencilGaps,pencilLinks]
  have h₀ := pencilLinks.cardinal hT
  have h₁ := Finset.card_le_card (subset q T)
  have h₂ := breaks h hd hc
  rw [Finset.card_sdiff_of_subset (subset q T)] at h₂
  omega

end pencilGaps
end Orchard

#print axioms Orchard.pencilGaps.positive
#print axioms Orchard.pencilGaps.breaks
#print axioms Orchard.pencilGaps.interval_count
