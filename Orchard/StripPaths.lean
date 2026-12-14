import Orchard.StripSystem

/-!
# Incidence data needed from a retained strip

The partners consist of whole central triples. For each of three other
seed rows and each central direction, one shifted regular pair avoiding
that direction suffices. No ordering or non-overlap of different strips
is used by the factor tests.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {S T A B : Finset Point} {p q r s : Point} {l : Set Point}

/-- An exact three-point line with named distinct original points. -/
structure Regular (S : Finset Point) (p q r : Point) : Prop where
  p_mem : p ∈ S
  q_mem : q ∈ S
  r_mem : r ∈ S
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  col : Collinear p q r
  card : (pointsOn S (line p q)).card = 3

namespace Regular

theorem third (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hc : (pointsOn S (line p q)).card = 3) : ∃ r, Regular S p q r := by
  have hp' : p ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hp,left_mem_line _ _⟩
  have hq' : q ∈ (pointsOn S (line p q)).erase p :=
    Finset.mem_erase.mpr ⟨hne.symm,mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩⟩
  have he : (((pointsOn S (line p q)).erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp',hc]
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 <
    (((pointsOn S (line p q)).erase p).erase q).card by omega)
  obtain ⟨hrq,hr'⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrp,hr''⟩ := Finset.mem_erase.mp hr'
  obtain ⟨hm,hl⟩ := mem_pointsOn.mp hr''
  exact ⟨r,hp,hq,hm,hne,hrp.symm,hrq.symm,hl,hc⟩

theorem swap (h : Regular S p q r) : Regular S q p r := by
  have he := line_unique (show IsLine (line p q) from ⟨p,q,h.pq,rfl⟩)
    (right_mem_line _ _) (left_mem_line _ _) h.pq.symm
  exact ⟨h.q_mem,h.p_mem,h.r_mem,h.pq.symm,h.qr,h.pr,
    (show r ∈ line q p by rw [← he]; exact h.col),by rw [← he,h.card]⟩

theorem swap_last (h : Regular S p q r) : Regular S p r q := by
  have he := line_unique (show IsLine (line p q) from ⟨p,q,h.pq,rfl⟩)
    (left_mem_line _ _) (show r ∈ line p q from h.col) h.pr
  exact ⟨h.p_mem,h.r_mem,h.q_mem,h.pr,h.pq,h.qr.symm,
    (show q ∈ line p r by rw [← he]; exact right_mem_line _ _),by rw [← he,h.card]⟩

theorem unique (h : Regular S p q r) (h' : Regular S p q s) : r = s := by
  let Z := pointsOn S (line p q)
  have hp : p ∈ Z := mem_pointsOn.mpr ⟨h.p_mem,left_mem_line _ _⟩
  have hq : q ∈ Z.erase p :=
    Finset.mem_erase.mpr ⟨h.pq.symm,mem_pointsOn.mpr ⟨h.q_mem,right_mem_line _ _⟩⟩
  have he : ((Z.erase p).erase q).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp,show Z.card = 3 from h.card]
  have hm (t : Point) (ht : Regular S p q t) : t ∈ (Z.erase p).erase q :=
    Finset.mem_erase.mpr ⟨ht.qr.symm,Finset.mem_erase.mpr
      ⟨ht.pr.symm,mem_pointsOn.mpr ⟨ht.r_mem,ht.col⟩⟩⟩
  exact Finset.card_le_one_iff.mp he (hm _ h) (hm _ h')

theorem through (h : Regular S p q r) (hl : IsLine l) (hp : p ∈ l) (hq : q ∈ l) :
    (pointsOn S l).card = 3 ∧ r ∈ l := by
  rw [line_unique hl hp hq h.pq]
  exact ⟨h.card,h.col⟩

theorem avoids (h : Regular S p q r) (hl : IsLine l) (hc : 4 ≤ (pointsOn S l).card)
    (hp : p ∈ l) : q ∉ l := by
  intro hq
  have := (h.through hl hp hq).1
  omega

end Regular

/-- At a fixed pivot a partner on an exact triple determines its mate.
    This applies to arbitrary subsets, before choosing any strip. -/
theorem mate_bound (p : Point) (h : ∀ q ∈ A, ∃ r ∈ B, Regular S p q r) :
    A.card ≤ B.card := by
  have hw (q : Point) : ∃ r, q ∈ A → r ∈ B ∧ Regular S p q r := by
    by_cases hq : q ∈ A
    · obtain ⟨r,hr⟩ := h q hq
      exact ⟨r,fun _ => hr⟩
    · exact ⟨p,fun h' => (hq h').elim⟩
  let f := fun q => Classical.choose (hw q)
  have hf (q : Point) (hq : q ∈ A) : f q ∈ B ∧ Regular S p q (f q) :=
    Classical.choose_spec (hw q) hq
  apply Finset.card_le_card_of_injOn f (fun q hq => (hf q hq).1)
  intro q hq r hr he
  have hm := (hf q hq).2.swap_last
  rw [he] at hm
  exact hm.unique (hf r hr).2.swap_last

/-- Incidences passed from the arrangement. The fourth seed row is
    the pivot itself. The other rows need only one surviving pair each
    when a central column is forbidden. -/
structure StripPath (S : Finset Point) (p : Point) (T : Finset Point) : Prop where
  size : 10 ≤ T.card
  pairs : ∀ q ∈ T, ∃ r ∈ T, Regular S p q r
  seed : ∃ (R : Finset Point) (F : Form ℝ), p ∈ R ∧ R ⊆ S ∧ 4 ≤ R.card ∧
    Supports p T F ∧ (∀ r ∈ R, F.value r.1 r.2 = 0) ∧
    ∀ r ∈ R, r ≠ p → ∀ l : Set Point, IsLine l → p ∈ l →
      ∃ q ∈ T, ∃ s ∈ T, q ∉ l ∧ s ∉ l ∧ Regular S r q s

def System.Paths (c : System S) : Prop :=
  ∀ p ∈ S, ∀ T ∈ c.strips p, StripPath S p T

namespace StripPath
variable (h : StripPath S p T)
include h

theorem subset : T ⊆ S.erase p := by
  intro q hq
  obtain ⟨r,_,hr⟩ := h.pairs q hq
  exact Finset.mem_erase.mpr ⟨hr.pq.symm,hr.q_mem⟩

theorem avoids (hl : IsLine l) (hp : p ∈ l) (hc : 4 ≤ (pointsOn S l).card) :
    ∀ q ∈ T, q ∉ l := by
  intro q hq
  obtain ⟨r,_,hr⟩ := h.pairs q hq
  exact hr.avoids hl hc hp

theorem at_most_two (hl : IsLine l) (hp : p ∈ l) :
    (pointsOn T l).card ≤ 2 := by
  by_cases he : (pointsOn T l).Nonempty
  · obtain ⟨q,hq⟩ := he
    obtain ⟨hm,hql⟩ := mem_pointsOn.mp hq
    obtain ⟨r,_,hr⟩ := h.pairs q hm
    have hs : pointsOn T l ⊆ (pointsOn S l).erase p := by
      intro x hx
      obtain ⟨hxt,hxl⟩ := mem_pointsOn.mp hx
      obtain ⟨hne,hxs⟩ := Finset.mem_erase.mp (h.subset hxt)
      exact Finset.mem_erase.mpr ⟨hne,mem_pointsOn.mpr ⟨hxs,hxl⟩⟩
    have hu := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (mem_pointsOn.mpr ⟨hr.p_mem,hp⟩),
      (hr.through hl hp hql).1] at hu
    exact hu
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    decide

theorem outside_eight (hl : IsLine l) (hp : p ∈ l) :
    8 ≤ (T \ pointsOn T l).card := by
  rw [Finset.card_sdiff_of_subset (show pointsOn T l ⊆ T from Finset.filter_subset _ _)]
  have := h.size
  have := h.at_most_two hl hp
  omega

theorem pair_bound (hs : A ⊆ T) (l : Set Point)
    (hit : ∀ q ∈ A, ∀ r ∈ T, Regular S p q r → q ∈ l ∨ r ∈ l) :
    A.card ≤ 2 * (pointsOn S l).card := by
  have he := Finset.card_sdiff_add_card_inter A (pointsOn S l)
  have hu := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := pointsOn S l))
  have hb : (A \ pointsOn S l).card ≤ (pointsOn S l).card := by
    apply mate_bound (S := S) p
    intro q hq
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r,hr,ht⟩ := h.pairs q (hs hm)
    have hl := (hit q hm r hr ht).resolve_left (fun h' => hn (mem_pointsOn.mpr ⟨ht.q_mem,h'⟩))
    exact ⟨r,mem_pointsOn.mpr ⟨ht.r_mem,hl⟩,ht⟩
  omega

end StripPath
end Orchard.RealRows

#print axioms Orchard.RealRows.mate_bound
#print axioms Orchard.RealRows.StripPath.outside_eight
#print axioms Orchard.RealRows.StripPath.pair_bound
