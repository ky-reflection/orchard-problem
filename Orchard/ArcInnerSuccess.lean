import Orchard.ArcInner

/-!
# Counting successes of the two endpoint fibres

Internal triples with three named labels are bounded by the smaller
of two rectangle sizes. The unnamed internal partners contribute a
square. With one omitted partner only one endpoint can be used.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ x : G} {A I O X Y T L : Finset G}

theorem arcN_none
    (hn : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ T, x+y+z=κ → False) : arcN κ X Y T = 0 := by
  have he : arcBox κ X Y T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
    exact hn _ hx _ hy _ hz (arcRefl_eq _ _ _)
  rw [arcN,he,card_empty,Nat.cast_zero]

theorem arcForbidden.zero (h : arcForbidden κ x X I) : arcN κ {x} X I = 0 :=
  arcN_none fun _ hu _ hy _ hz he => h _ hy _ hz (by
    rw [← mem_singleton.mp hu,← he]; abel)

namespace ArcInner

variable (p : ArcInner κ A I O X Y T L)
include p

theorem both_endpoints :
    arcN κ (X ∪ Y) (X ∪ Y) I ≤ 2*arcN κ X Y T := by
  have hxy : arcN κ X Y I ≤ arcN κ X Y T :=
    arcN_restrict fun _ hx _ hy _ hz hs => ⟨hx,hy,p.xy _ hx _ hy _ hz hs⟩
  rw [arcN_split _ p.separate,arcN_split₂ _ p.separate,arcN_split₂ _ p.separate,
    arcN_none p.xx,arcN_none p.yy,arcN_swap κ Y X I]
  linarith only [hxy]

theorem with_common :
    arcN κ (X ∪ Y) T I ≤ 2*arcN κ X Y T := by
  have hxt : arcN κ X T I ≤ arcN κ X T Y :=
    arcN_restrict fun _ hx _ hy _ hz hs => ⟨hx,hy,p.xt _ hx _ hy _ hz hs⟩
  have hyt : arcN κ Y T I ≤ arcN κ Y T X :=
    arcN_restrict fun _ hx _ hy _ hz hs => ⟨hx,hy,p.yt _ hx _ hy _ hz hs⟩
  rw [arcN_flip κ X T Y] at hxt
  rw [← arcN_rotate κ X Y T] at hyt
  rw [arcN_split _ p.separate]
  linarith only [hxt,hyt]

theorem internal :
    arcN κ (X ∪ Y) I I ≤
      4*min ((X.card:ℤ)*Y.card) ((X.card:ℤ)*T.card)+(L.card:ℤ)*L.card := by
  have he : arcN κ (X ∪ Y) I I = arcN κ (X ∪ Y) (X ∪ Y) I +
      arcN κ (X ∪ Y) T I + arcN κ (X ∪ Y) L I := by
    rw [← arcN_split₂ _ p.named,← arcN_split₂ _ p.apart',p.inside]
  have hL : arcN κ (X ∪ Y) L I ≤ arcN κ (X ∪ Y) L L :=
    arcN_restrict fun _ hx _ hy _ hz hs => ⟨hx,hy,p.intermediate hx hy hz hs⟩
  have hT : arcN κ X Y T ≤ (X.card:ℤ)*T.card := by
    rw [arcN_flip]
    exact arcN_bound _ _ _ _
  have hh := le_min (arcN_bound κ X Y T) hT
  linarith only [hh,he,p.both_endpoints,p.with_common,hL,arcN_right κ (X ∪ Y) L L]

theorem per_outside (hx : x ∈ O) :
    arcN κ {x} (X ∪ Y) I ≤ (Y.card:ℤ) := by
  rw [arcN_split₂ _ p.separate]
  rcases p.exclusive _ hx with hn|hn
  · rw [hn.zero,zero_add]
    simpa only [card_singleton,Nat.cast_one,one_mul] using arcN_bound κ {x} Y I
  rw [hn.zero,add_zero]
  apply le_trans _ (Int.ofNat_le.mpr p.ordered)
  simpa only [card_singleton,Nat.cast_one,one_mul] using arcN_bound κ {x} X I

theorem external :
    arcN κ (X ∪ Y) O I ≤ (O.card:ℤ)*Y.card := by
  have hh := sum_le_sum (s := O) fun _ hx => p.per_outside hx
  rw [← arcN_rows,sum_const,nsmul_eq_mul,arcN_swap] at hh
  exact hh

theorem successes :
    arcN κ (X ∪ Y) A A ≤ 4*min ((X.card:ℤ)*Y.card) ((X.card:ℤ)*T.card) +
      (L.card:ℤ)*L.card + 2*O.card*Y.card + (O.card:ℤ)*O.card := by
  have he := arcN_square κ (X ∪ Y) p.apart
  rw [p.whole] at he
  linarith only [p.internal,p.external,he,arcN_right κ (X ∪ Y) O O]

end ArcInner
end Orchard

#print axioms Orchard.ArcInner.internal
#print axioms Orchard.ArcInner.external
#print axioms Orchard.ArcInner.successes
