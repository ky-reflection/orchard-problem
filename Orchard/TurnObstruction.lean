import Orchard.BrokenCenter

/-!
# An obstruction on every pivot

Suppose all chambers along the pivot are good. In a positive central
chamber mark the third original at the opposite vertex. Crossing
both lines at a pivot triple preserves this mark and its sign if the
intervening chamber is triangular. Among the positive chambers with
the initial mark and sign choose one with fewest differing signs
from the opposite sector. A side directed toward the latter strictly
reduces the number of differences. Hence some intervening chamber
must be nontriangular.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A B : Finset Point} {p x y u r : Point}

def HasMark (S A : Finset Point) (p u : Point) : Prop :=
  ∃ x y, Face S A p x y ∧ Regular S x y u

def differences (S A B : Finset Point) :=
  S.filter fun q => ¬ (q ∈ A ↔ q ∈ B)

theorem differing_side (ha : A ∈ positiveSides S p) (hb : B ∈ positiveSides S p)
    (hne : A ≠ B) : ∃ x ∈ sides S A, x ≠ p ∧ ¬ (x ∈ A ↔ x ∈ B) := by
  obtain ⟨ha,hm⟩ := mem_filter.mp ha
  obtain ⟨hb,hn⟩ := mem_filter.mp hb
  have hc := (mem_filter.mp ha).1
  obtain ⟨hs,v,hv⟩ := mem_chambers.mp (mem_filter.mp hb).1
  by_contra! he
  have hw : Weak S A v := by
    apply (defines_sides hc).2
    intro q hq
    have hh : q ∈ A ↔ q ∈ B := by
      by_cases h : q = p
      · subst q
        exact iff_of_true hm hn
      exact he q hq h
    rw [signed_congr hh]
    exact (hv q (sides_subset _ _ hq)).le
  apply hne
  ext q
  by_cases hq : q ∈ S
  · exact (hw.sign hq (hv.ne hq)).trans (hv.sign hq).symm
  exact iff_of_false (fun h => hq ((mem_chambers.mp hc).1 h)) (fun h => hq (hs h))

theorem fewer_signs (ha : A ∈ positiveSides S p) (hb : B ∈ positiveSides S p)
    (hr : Regular S p x r) (hn : ¬ (x ∈ A ↔ x ∈ B)) :
    (differences S (flip (flip A x) r) B).card < (differences S A B).card := by
  obtain ⟨hc,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hd,hp'⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hn' : ¬ (r ∈ A ↔ r ∈ B) := fun h =>
    hn (wall_sign hc hd hp hp' hr.r_mem hr.pr h hr.q_mem hr.pq.symm hr.swap_last.col)
  have hx : x ∉ differences S (flip (flip A x) r) B := by
    intro h
    apply (mem_filter.mp h).2
    rw [mem_flip hr.qr,mem_flip_self]
    by_cases h₁ : x ∈ A
    · exact iff_of_false (fun hh => hh h₁) (fun h₂ => hn (iff_of_true h₁ h₂))
    · exact iff_of_true h₁ (by_contra fun h₂ => hn (iff_of_false h₁ h₂))
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht,?_⟩
    by_cases h : t = x
    · subst t
      exact hn
    by_cases h' : t = r
    · subst t
      exact hn'
    rwa [mem_flip h',mem_flip h] at he
  · exact fun h => hx (h (mem_filter.mpr ⟨hr.q_mem,hn⟩))

theorem mark_at (ha : A ∈ positiveSides S p) (hg : Good S A) :
    ∃ u, HasMark S A p u := by
  have hp := (mem_filter.mp (mem_filter.mp ha).1).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((sides S A).erase p).card by
    rw [card_erase_of_mem hp,hg.1.2]; decide)
  obtain ⟨hxp,hx⟩ := mem_erase.mp hx
  obtain ⟨y,hy,hyp,hyx,_⟩ := hg.1.third hp hx hxp.symm
  obtain ⟨u,hu⟩ := Regular.third (sides_subset _ _ hx) (sides_subset _ _ hy) hyx.symm
    (hg.2 _ hx _ hy hyx.symm)
  exact ⟨u,x,y,⟨hg.1,hp,hx,hy,hxp.symm,hyp.symm,hyx.symm⟩,hu⟩

theorem HasMark.at_side (h : HasMark S A p u) (hx : x ∈ sides S A) (hne : x ≠ p) :
    ∃ y, Face S A p x y ∧ Regular S x y u := by
  obtain ⟨a,b,hf,hu⟩ := h
  rcases (hf.cases hx).resolve_left hne with rfl | rfl
  · exact ⟨_,hf,hu⟩
  · exact ⟨_,hf.swap,hu.swap⟩

theorem HasMark.mem (h : HasMark S A p u) (hs : Spans S) : u ∈ S.erase p := by
  obtain ⟨a,b,hf,hu⟩ := h
  refine mem_erase.mpr ⟨?_,hu.r_mem⟩
  intro he
  subst u
  exact hf.cycle.outside hs hu.col

theorem positive_cross (hs : Spans S) (ha : A ∈ positiveSides S p)
    (hf : Face S A p x y) (hu : Regular S x y u) (hr : Regular S p x r)
    (ht : Tri S (flip A x)) (hc : ¬ BrokenCenter S p) :
    let D := flip (flip A x) r
    D ∈ positiveSides S p ∧ HasMark S D p u ∧ (u ∈ D ↔ u ∈ A) := by
  let D := flip (flip A x) r
  have f := hf.cycle.swap.turn hs ht hr.swap hu
  have hp : p ∈ sides S D := ht.rotate f.second f.first hr.swap_last.swap.swap_last
  have hd : D ∈ chambers S := flip_chamber f.second
  have hg : Good S D := by_contra fun h => hc ⟨D,hd,hp,h⟩
  have hr' : r ∈ sides S D := flip_side f.second
  obtain ⟨z,hz,hzp,hzr,_⟩ := hg.1.third hp hr' hr.pr
  have f' : Face S D p r z := ⟨hg.1,hp,hr',hz,hr.pr,hzp.symm,hzr.symm⟩
  obtain ⟨v,hv⟩ := Regular.third hr.r_mem (sides_subset _ _ hz) hzr.symm (hg.2 _ hr' _ hz hzr.symm)
  have hb : Tri S (flip D r) := by unfold D; rw [flip_flip]; exact ht
  have fk := f'.cycle.swap.turn hs hb hr.swap_last.swap hv
  unfold D at fk
  rw [flip_flip] at fk
  have he := ht.unique f.first f.second f.pq f.third f.pr.symm f.qr.symm
    fk.third fk.qr.symm fk.pr.symm
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hp⟩,?_⟩,⟨r,z,f',he.symm ▸ hv⟩,?_⟩
  · rw [mem_flip hr.pr,mem_flip hr.pq]
    exact (mem_filter.mp ha).2
  · rw [mem_flip f.qr.symm,mem_flip hu.pr.symm]

theorem turn_obstruction (hs : Spans S) (hp : p ∈ S) (hc : ¬ BrokenCenter S p) :
    ∃ A ∈ positiveSides S p, ∃ x ∈ sides S A, x ≠ p ∧ ¬ Tri S (flip A x) := by
  obtain ⟨w⟩ := sweep_exists hp
  have hi : 0+1 < w.m := w.two hs hp
  have hA : w.A 0 ∈ positiveSides S p :=
    mem_filter.mpr ⟨mem_filter.mpr (w.wall 0 hi),w.fixed 0 hi⟩
  have hg (A : Finset Point) (ha : A ∈ positiveSides S p) : Good S A :=
    by_contra fun hn => hc ⟨A,(mem_filter.mp (mem_filter.mp ha).1).1,
      (mem_filter.mp (mem_filter.mp ha).1).2,hn⟩
  obtain ⟨u,hu⟩ := mark_at hA (hg _ hA)
  let B := flip (S \ w.A 0) p
  have hB : B ∈ positiveSides S p := twin_positive hA
  have hn : ¬ (u ∈ w.A 0 ↔ u ∈ B) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp (hu.mem hs)
    unfold B
    rw [mem_flip hne,mem_sdiff,and_iff_right hm]
    exact fun he => by
      have hnu : u ∉ w.A 0 := fun h => he.mp h h
      exact hnu (he.mpr hnu)
  let F := (positiveSides S p).filter fun A => HasMark S A p u ∧ ¬ (u ∈ A ↔ u ∈ B)
  obtain ⟨A,hA',hmin⟩ := F.exists_min_image (fun A => (differences S A B).card)
    ⟨w.A 0,mem_filter.mpr ⟨hA,hu,hn⟩⟩
  obtain ⟨ha,hu',hnu⟩ := mem_filter.mp hA'
  obtain ⟨x,hx,hxp,hx'⟩ := differing_side ha hB (fun he => hnu (by rw [he]))
  obtain ⟨y,hf,hm⟩ := hu'.at_side hx hxp
  obtain ⟨r,hr⟩ := Regular.third hp (sides_subset _ _ hx) hxp.symm
    ((hg _ ha).2 _ hf.first _ hx hxp.symm)
  refine ⟨A,ha,x,hx,hxp,fun ht => ?_⟩
  obtain ⟨hd,hm',he⟩ := positive_cross hs ha hf hm hr ht hc
  have hmem : flip (flip A x) r ∈ F :=
    mem_filter.mpr ⟨hd,hm',fun hh => hnu (he.symm.trans hh)⟩
  exact (hmin _ hmem).not_gt (fewer_signs ha hB hr hx')

end Orchard.Dual

#print axioms Orchard.Dual.differing_side
#print axioms Orchard.Dual.fewer_signs
#print axioms Orchard.Dual.positive_cross
#print axioms Orchard.Dual.turn_obstruction
