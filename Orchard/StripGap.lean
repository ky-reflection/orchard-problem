import Orchard.StripRays

/-!
# The two gaps before a transverse row reenters the partners

Follow the group increment from the pivot in both directions.
The two gaps use disjoint labels apart from the pivot, as long as
fewer labels are omitted than there are columns. The first partner
met can only be the start of the increasing string or the end of
the decreasing string.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {p : Point}
  {κ : G} {g : Point → G} {d : Run} {i j a b : ℕ}

def Run.unused (d : Run) (W : Finset Point) (g : Point → G) :=
  W.image g \ d.partners.image g

structure Gap (d : Run) (W : Finset Point) (p : Point) (g : Point → G) (a : ℕ) : Prop where
  positive : 0 < a
  inside : ∀ t < a, g p + t • d.delta p g ∈ d.unused W g
  outside : g p + a • d.delta p g ∉ d.unused W g

omit [AddCommGroup G] in
theorem Run.flip_unused (W : Finset Point) (d : Run) (g : Point → G) :
    d.flip.unused W g = d.unused W g := by rw [unused,partners_flip,unused]

namespace Labelled

variable (h : Labelled S W κ g p d)
include h

theorem partners_sub : d.partners ⊆ W := subset_union_left.trans h.inside

theorem unused_card : (d.unused W g).card + 2*d.m = W.card := by
  have hc := card_sdiff_add_card_eq_card (image_mono (f := g) h.partners_sub)
  rwa [h.model.card_labels,card_image_of_injOn (h.model.inj.mono h.partners_sub),h.valid.card] at hc

theorem pivot_unused : g p ∈ d.unused W g := by
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ h.pivot,?_⟩
  intro hp
  obtain ⟨q,hq,he⟩ := mem_image.mp hp
  have hh := h.model.inj (h.partners_sub hq) h.pivot he
  subst q
  exact disjoint_left.mp h.valid.row_disjoint hq (by simp [Run.rows])

theorem gap_exists (hu : (d.unused W g).card < d.m) :
    ∃ a ≤ (d.unused W g).card, Gap d W p g a := by
  let f := fun i : ℕ => g p + i • d.delta p g
  let n := (d.unused W g).card
  have he : ∃ i ≤ n, f i ∉ d.unused W g := by
    by_contra! he
    have hi : Set.InjOn f ↑(range (n+1)) := by
      intro i hi j hj hij
      rw [mem_coe,mem_range] at hi hj
      exact h.translate_inj (by omega) (by omega) (add_left_cancel hij)
    have hc := card_le_card_of_injOn f (s := range (n+1)) (t := d.unused W g)
      (fun i hi => he i (by have := mem_range.mp hi; omega)) hi
    rw [card_range] at hc
    omega
  let a := Nat.find he
  obtain ⟨ha',ha⟩ : a ≤ n ∧ f a ∉ d.unused W g := Nat.find_spec he
  have hb : ∀ t < a, f t ∈ d.unused W g := fun t ht =>
    by_contra fun h' => Nat.find_min he ht ⟨by omega,h'⟩
  have hpos : 0 < a := by
    by_contra! hn
    have h₀ : f a = g p := by simp [f,show a=0 by omega]
    exact ha (h₀.symm ▸ h.pivot_unused)
  exact ⟨a,ha',hpos,hb,ha⟩

theorem gap_sum (hu : (d.unused W g).card < d.m)
    (ha : Gap d W p g a) (hb : Gap d.flip W p g b) :
    a + b ≤ (d.unused W g).card + 1 := by
  by_contra! hn
  let n := (d.unused W g).card
  let δ := d.delta p g
  let f := fun i : ℕ => g p - (b-1) • δ + i • δ
  have hi : Set.InjOn f ↑(range (n+1)) := by
    intro i hi j hj hij
    rw [mem_coe,mem_range] at hi hj
    exact h.translate_inj (by omega) (by omega) (add_left_cancel hij)
  have hf : ∀ i ∈ range (n+1), f i ∈ d.unused W g := by
    intro i hi
    rw [mem_range] at hi
    have := hb.positive
    rcases le_or_gt (b-1) i with hi'|hi'
    · let t := i-(b-1)
      have he : f i = g p + t • δ := by
        dsimp only [f]
        rw [show i = t+(b-1) by omega,add_smul]
        abel
      rw [he]
      exact ha.inside t (by omega)
    let t := b-1-i
    have he : f i = g p + t • d.flip.delta p g := by
      dsimp only [f]
      rw [h.flip_delta,smul_neg,show b-1 = t+i by omega,add_smul]
      dsimp only [δ]
      abel
    rw [he,← Run.flip_unused]
    exact hb.inside t (by omega)
  have hc := card_le_card_of_injOn f (fun i hi => hf i hi) hi
  rw [card_range] at hc
  omega

theorem gap_end (ha : Gap d W p g a) :
    g p + a • d.delta p g ∉ W.image g ∨
    g p + a • d.delta p g = g (d.q 0) ∨
    g p + a • d.delta p g = g (d.r (d.m-1)) := by
  by_cases he : g p + a • d.delta p g ∈ W.image g
  · have hh : g p + a • d.delta p g ∈ d.partners.image g :=
      by_contra fun hn => ha.outside (mem_sdiff.mpr ⟨he,hn⟩)
    obtain ⟨y,hy,hgy⟩ := mem_image.mp hh
    have hp := ha.positive
    have hn := (mem_sdiff.mp (ha.inside (a-1) (by omega))).2
    have hstep : g p + a • d.delta p g = g p + (a-1) • d.delta p g + d.delta p g := by
      rw [add_assoc,← succ_nsmul,Nat.sub_add_cancel hp]
    right
    rcases Run.partners_cases hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · cases i with
      | zero => exact .inl hgy.symm
      | succ i =>
        rw [h.first_step hi,hstep] at hgy
        exact (hn (mem_image.mpr ⟨_,Run.q_mem (i := i) (by omega),add_right_cancel hgy⟩)).elim
    by_cases hi' : i+1 < d.m
    · apply False.elim
      apply hn
      refine mem_image.mpr ⟨_,Run.r_mem hi',?_⟩
      rw [h.second_step hi',hgy,hstep,add_sub_cancel_right]
    rw [show d.m-1=i by omega]
    exact .inr hgy.symm
  exact .inl he

end Labelled
end Orchard.RealRows

#print axioms Orchard.RealRows.Labelled.gap_exists
#print axioms Orchard.RealRows.Labelled.gap_sum
#print axioms Orchard.RealRows.Labelled.gap_end
