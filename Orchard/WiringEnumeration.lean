import Orchard.WiringOrder

/-!
# Enumerating doubled projections

The lexicographic ranks of distinct coordinate pairs index all the
cells. Every initial segment cut between two unequal primary values
has even size when each primary value occurs twice.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {a b c : α} {X Y : α → ℝ}
  {v : ℕ → α} {m : ℕ}

def Separates (T : Finset α) (X Y : α → ℝ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, X a = X b → Y a = Y b → a = b

def Twice (T : Finset α) (X : α → ℝ) : Prop :=
  ∀ a ∈ T, (T.filter fun b => X b = X a).card = 2

theorem Twice.neg (h : Twice T X) : Twice T (-X) := by
  intro a ha
  simpa only [Pi.neg_apply,neg_inj] using h a ha

theorem Separates.neg (h : Separates T X Y) : Separates T (-X) Y := by
  intro a ha b hb he
  simp only [Pi.neg_apply,neg_inj] at he
  exact h a ha b hb he

theorem rank_lt (ha : a ∈ T) (hab : Before X Y a b) :
    rank T X Y a < rank T X Y b := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro c hc
    obtain ⟨hc,hca⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨hc,?_⟩
    unfold Before at *
    grind
  intro hs
  have := (mem_filter.mp (hs (mem_filter.mpr ⟨ha,hab⟩))).2
  simp [Before] at this

theorem Separates.cases (h : Separates T X Y) (ha : a ∈ T) (hb : b ∈ T) :
    a = b ∨ Before X Y a b ∨ Before X Y b a := by
  specialize h _ ha _ hb
  unfold Before
  grind

theorem Separates.indexed (h : Separates T X Y) (ht : T.Nonempty) :
    ∃ v, Indexed T (Before X Y) v := by
  have he : T.image (rank T X Y) = range T.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      apply mem_range.mpr
      apply card_lt_card
      refine ⟨filter_subset _ _,fun hs => ?_⟩
      have := (mem_filter.mp (hs ha)).2
      simp [Before] at this
    rw [card_range,card_image_iff.mpr]
    intro a ha b hb he
    rcases h.cases ha hb with e|h₁|h₂
    · exact e
    · exact False.elim ((rank_lt ha h₁).ne he)
    exact False.elim ((rank_lt hb h₂).ne he.symm)
  obtain ⟨a,ha⟩ := ht
  have hv (i : ℕ) : ∃ b ∈ T, i < T.card → rank T X Y b = i := by
    by_cases hi : i < T.card
    · have hm : i ∈ T.image (rank T X Y) := he ▸ mem_range.mpr hi
      obtain ⟨b,hb,e⟩ := mem_image.mp hm
      exact ⟨b,hb,fun _ => e⟩
    exact ⟨a,ha,fun e => False.elim (hi e)⟩
  choose v hv₁ hv₂ using hv
  refine ⟨v,fun i _ => hv₁ i,?_,?_⟩
  · intro b hb
    have hi : rank T X Y b < T.card := mem_range.mp (he ▸ mem_image_of_mem (rank T X Y) hb)
    refine ⟨_,hi,?_⟩
    have hr := hv₂ _ hi
    rcases h.cases (hv₁ _) hb with e|h₁|h₂
    · exact e
    · exact False.elim ((rank_lt (hv₁ _) h₁).ne hr)
    exact False.elim ((rank_lt hb h₂).ne hr.symm)
  intro i hi j hj
  have h₁ := hv₂ i hi
  have h₂ := hv₂ j hj
  constructor
  · intro hab
    have := rank_lt (hv₁ i) hab
    omega
  intro hij
  rcases h.cases (hv₁ i) (hv₁ j) with e|hij|hji
  · rw [e] at h₁
    omega
  · exact hij
  have := rank_lt (hv₁ j) hji
  omega

theorem Twice.below (h : Twice T X) (u : ℝ) :
    (T.filter fun a => X a < u).card % 2 = 0 := by
  let U := T.filter fun a => X a < u
  have hc : U.card = (U.image X).card * 2 := by
    rw [card_eq_sum_card_image X U]
    apply sum_const_nat
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    rw [← h _ ha]
    congr 1
    ext b
    simp only [U,mem_filter]
    grind
  change U.card % 2 = 0
  omega

theorem Indexed.paired (hv : Indexed T (Before X Y) v) (hx : Twice T X)
    (ht : T.card = 2*m) {i : ℕ} (hi : i < m) :
    X (v (2*i)) = X (v (2*i+1)) := by
  have h₀ : 2*i < T.card := by omega
  have h₁ : 2*i+1 < T.card := by omega
  have hb := (hv.order _ h₀ _ h₁).mpr (by omega)
  rcases hb with hb|hb
  · have he : ((range T.card).filter fun j => X (v j) < X (v (2*i+1))) = range (2*i+1) := by
      ext j
      simp only [mem_filter,mem_range]
      constructor
      · exact fun e => (hv.order _ e.1 _ h₁).mp (.inl e.2)
      intro hj
      refine ⟨by omega,?_⟩
      rcases lt_or_eq_of_le (by omega : j ≤ 2*i) with hlt|rfl
      · have hu := (hv.order _ (hlt.trans h₀) _ h₀).mpr hlt
        unfold Before at hu
        grind
      exact hb
    have hcard := hv.relabel.filter_card
      (P := fun j => X (v j) < X (v (2*i+1))) (Q := fun a => X a < X (v (2*i+1)))
      (fun _ _ => Iff.rfl)
    rw [he,card_range] at hcard
    have := hx.below (X (v (2*i+1)))
    omega
  exact hb.1

end Orchard.Wiring

#print axioms Orchard.Wiring.Separates.indexed
#print axioms Orchard.Wiring.Indexed.paired
