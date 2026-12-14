import Orchard.DualErrors

/-!
# Antipodal chambers and failed patches

Negating a vector complements all strict signs. It preserves each
named side and commutes with crossing that side. Consequently a patch
of any radius has the same status at the two antipodal chambers.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {p q : Point} {x : V} {d : ℕ}

theorem signed_antipode (A : Finset Point) (hp : p ∈ S) (x : V) :
    signed (S \ A) p (opposite x) = signed A p x := by
  by_cases ha : p ∈ A <;> simp [signed,hp,ha]

theorem strict_antipode {T : Finset Point} (h : Strict T A x) (ht : T ⊆ S) :
    Strict T (S \ A) (opposite x) := by
  intro q hq
  rw [signed_antipode A (ht hq)]
  exact h q hq

theorem Weak.antipode (h : Weak S A x) : Weak S (S \ A) (opposite x) := by
  intro q hq
  rw [signed_antipode A hq]
  exact h q hq

theorem antipode_chamber (ha : A ∈ chambers S) : S \ A ∈ chambers S := by
  obtain ⟨_,x,hx⟩ := mem_chambers.mp ha
  exact mem_chambers.mpr ⟨sdiff_subset,_,strict_antipode hx (Finset.Subset.refl _)⟩

theorem double_antipode (ha : A ∈ chambers S) : S \ (S \ A) = A := by
  have hs := (mem_chambers.mp ha).1
  ext q
  simp only [mem_sdiff]
  exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨hs h,fun hh => hh.2 h⟩⟩

theorem antipode_side (ha : A ∈ chambers S) (hp : p ∈ sides S A) :
    p ∈ sides S (S \ A) := by
  have hs := sides_subset _ _ hp
  obtain ⟨x,hp',hx⟩ := (mem_sides (mem_chambers.mp ha).1 hs).mp hp
  exact (mem_sides sdiff_subset hs).mpr
    ⟨opposite x,by rw [val_opposite,hp',neg_zero],strict_antipode hx (erase_subset _ _)⟩

theorem antipode_sides (ha : A ∈ chambers S) : sides S (S \ A) = sides S A := by
  apply Finset.Subset.antisymm
  · intro p hp
    have h := antipode_side (antipode_chamber ha) hp
    rwa [double_antipode ha] at h
  · exact fun _ hp => antipode_side ha hp

theorem antipode_flip (A : Finset Point) (hp : p ∈ S) :
    flip (S \ A) p = S \ flip A p := by
  ext q
  by_cases he : q = p
  · subst q
    simp [hp]
  rw [mem_flip he,mem_sdiff,mem_sdiff,mem_flip he]

theorem Tri.antipode (h : Tri S A) : Tri S (S \ A) :=
  ⟨antipode_chamber h.1,by rw [antipode_sides h.1,h.2]⟩

theorem Good.antipode (h : Good S A) : Good S (S \ A) := by
  refine ⟨h.1.antipode,?_⟩
  rw [antipode_sides h.1.1]
  exact h.2

theorem Patch.antipode (h : Patch S A d) : Patch S (S \ A) d := by
  induction d generalizing A with
  | zero => exact h.good.antipode
  | succ d ih =>
    refine ⟨h.good.antipode,?_⟩
    intro p hp
    rw [antipode_sides h.tri.1] at hp
    rw [antipode_flip _ (sides_subset _ _ hp)]
    exact ih (h.cross hp)

theorem failed_antipode (h : A ∈ failed S d) : S \ A ∈ failed S d := by
  obtain ⟨ha,hn⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨antipode_chamber ha,fun he => hn ?_⟩
  have := he.antipode
  rwa [double_antipode ha] at this

def positiveFailures (S : Finset Point) (d : ℕ) (p : Point) :=
  ((failed S d).filter fun A => p ∈ sides S A).filter fun A => p ∈ A

theorem positiveFailures_le (S : Finset Point) (d : ℕ) (p : Point) :
    2*(positiveFailures S d p).card ≤ errors S d p := by
  let F := (failed S d).filter fun A => p ∈ sides S A
  have he := card_filter_add_card_filter_not (s := F) (fun A => p ∈ A)
  have hs {A : Finset Point} (h : A ∈ positiveFailures S d p) : A ∈ chambers S :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hc : (positiveFailures S d p).card ≤ (F.filter fun A => p ∉ A).card := by
    apply card_le_card_of_injOn (fun A => S \ A)
    · intro A hA
      obtain ⟨hm,hp⟩ := mem_filter.mp hA
      obtain ⟨ha,hp'⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨failed_antipode ha,antipode_side (mem_filter.mp ha).1 hp'⟩,fun h => (mem_sdiff.mp h).2 hp⟩
    · intro A hA B hB heq
      have h := congrArg (fun T => S \ T) heq
      dsimp only at h
      rwa [double_antipode (hs hA),double_antipode (hs hB)] at h
  change 2*(F.filter fun A => p ∈ A).card ≤ F.card
  change (F.filter fun A => p ∈ A).card ≤ _ at hc
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Patch.antipode
#print axioms Orchard.Dual.positiveFailures_le
