import Orchard.CoarseTail

/-!
# Accounting for exterior partners of all interior pivots

At an interior pivot an exterior partner either has an exterior
mate or uses a distinct interior intersection of the strip.
The first exception costs at most one per ordered exterior pair
when all interior pivots are combined.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S I T : Finset Point} {F G : Form ℝ} {p : Point}

def pairedOff (S I : Finset Point) (p : Point) :=
  (S \ I).filter fun q => ∃ r ∈ (S \ I), Regular S p q r

theorem pairedOff_budget (S I : Finset Point) :
    (∑ p ∈ I, ((pairedOff S I p).card : ℤ)) ≤
      (S \ I).card * ((S \ I).card - 1 : ℤ) := by
  have hx (q : Point) (hq : q ∈ (S \ I)) :
      ((I.filter fun p => ∃ r ∈ (S \ I), Regular S p q r).card : ℤ) ≤
        (S \ I).card - (1:ℤ) := by
    have he : (I.filter fun p => ∃ r ∈ (S \ I), Regular S p q r).card ≤
        ((S \ I).erase q).card := by
      apply mate_bound (S := S) q
      intro p hp
      obtain ⟨_,r,hr,h⟩ := mem_filter.mp hp
      exact ⟨r,mem_erase.mpr ⟨h.qr.symm,hr⟩,h.swap⟩
    have := card_erase_add_one hq
    omega
  have hh := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hh
  simp only [pairedOff,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hh ⊢
  rwa [sum_comm]

theorem Supports.eight (h : Supports p T G) (hf : F.full) (hl : F.noLine)
    (hp : p ∈ zeroSet S F) (ht : T ⊆ S.erase p) (hn : ¬ T ⊆ zeroSet S F) :
    (zeroSet S F ∩ T).card ≤ 8 := by
  obtain ⟨q,hq,hq'⟩ := not_subset.mp hn
  have he : F.value q.1 q.2 ≠ 0 :=
    fun h => hq' (mem_zeroSet.mpr ⟨(mem_erase.mp (ht hq)).2,h⟩)
  have hg : Supports q (insert p T) G := by
    refine ⟨h.1,h.2.2 q hq,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    exacts [h.2.1,h.2.2 r hr]
  have hu := hg.nine (S := S) hf hl he
  have he' : insert p (zeroSet S F ∩ T) ⊆ zeroSet S F ∩ insert p T :=
    insert_subset (mem_inter.mpr ⟨hp,mem_insert_self _ _⟩)
      (inter_subset_inter Subset.rfl (subset_insert _ _))
  have hb := (card_le_card he').trans hu
  rw [card_insert_of_notMem (fun hh => (mem_erase.mp (ht (mem_inter.mp hh).2)).1 rfl)] at hb
  omega

def mixedOff (S I : Finset Point) (p : Point) := (S \ I) \ pairedOff S I p

theorem StripPath.mixed_le (h : StripPath S p T) (I : Finset Point) :
    (mixedOff S I p ∩ T).card ≤ (I ∩ T).card := by
  apply mate_bound (S := S) p
  intro q hq
  obtain ⟨hm,hq⟩ := mem_inter.mp hq
  obtain ⟨r,hr,he⟩ := h.pairs q hq
  refine ⟨r,mem_inter.mpr ⟨?_,hr⟩,he⟩
  by_contra hn
  exact (mem_sdiff.mp hm).2 (mem_filter.mpr
    ⟨(mem_sdiff.mp hm).1,r,mem_sdiff.mpr ⟨he.r_mem,hn⟩,he⟩)

theorem mixed_disjoint (ht : T ⊆ I) : mixedOff S I p ∩ T = ∅ := by
  apply disjoint_iff_inter_eq_empty.mp
  exact disjoint_left.mpr fun _ hm h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2 (ht h)

theorem total_one_free {α : Type} (L : List α) (f : α → ℤ) (k : ℤ)
    (hle : ∀ t ∈ L, f t ≤ k) (he : ∃ t ∈ L, f t = 0) :
    total L f + k ≤ L.length * k := by
  induction L with
  | nil => simp at he
  | cons x L ih =>
    rw [OrchardIncidence.cons_sum,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hl : ∀ t ∈ L, f t ≤ k := fun _ h => hle _ (List.mem_cons_of_mem _ h)
    obtain ⟨t,ht,h⟩ := he
    rcases List.mem_cons.mp ht with rfl|ht
    · have hh := OrchardLosses.total_le L (f := f) (g := fun _ => k) hl
      rw [OrchardLosses.total_const] at hh
      omega
    have := hle x List.mem_cons_self
    have := ih hl ⟨t,ht,h⟩
    omega

end Orchard.RealRows

#print axioms Orchard.RealRows.pairedOff_budget
#print axioms Orchard.RealRows.Supports.eight
#print axioms Orchard.RealRows.StripPath.mixed_le
#print axioms Orchard.RealRows.total_one_free
