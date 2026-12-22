import Orchard.GuardedCredit

/-!
# The two kinds of requests at a frozen direction

A base request uses the two supports other than the frozen one.
A side request comes from a triangle with a good exit across the
frozen support and a nontriangular neighbour across the other one.
At a fixed vertex and support the two kinds cannot coexist.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A B : Finset Point} {p q x r : Point} {l : Set Point} {v : V}

def sideDemand (S : Finset Point) :=
  ((broken S 0 \ guarded S).filter (NoHigh S)).filter fun A => (forward S A 0).Nonempty

def baseFees (S : Finset Point) (r : Point) (l : Set Point) :=
  (requests S r l).filter fun A =>
    ∀ p ∈ sides S A, p ∈ l → ¬ Good S (flip A p)

def sideFees (S : Finset Point) (r : Point) (l : Set Point) :=
  (atVertex S r l).filter fun A =>
    ¬ Good S A ∧ Good S (flip A r) ∧ ∀ p ∈ sides S A, r ≠ p → p ∈ l → ¬ Tri S (flip A p)

def fees (S : Finset Point) (r : Point) (l : Set Point) := baseFees S r l ∪ sideFees S r l

theorem side_frozen (hs : Spans S) (hf : Face S A x p q) (hr : Regular S x p r)
    (ha : ¬ Good S A) (hd : ¬ Good S (flip (flip A p) r)) :
    Frozen S x (line x p) := by
  intro B _ hb hv hg hg'
  obtain ⟨v,hv,hz⟩ := hv
  obtain ⟨w,hw,hA,he⟩ : ∃ w, (w = cross x p ∨ w = opposite (cross x p)) ∧
      Weak S A w ∧ ∀ t : Point, val t w = 0 ↔ t ∈ line x p := by
    rcases hf.tri.vertex hf.first hf.second hf.pq with h | h
    · exact ⟨_,Or.inl rfl,h,fun _ => cross_zero⟩
    · exact ⟨_,Or.inr rfl,h,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  obtain ⟨C,hC,hC',hc,hcw⟩ := matching_ray hv hz hf.pq (hf.outside hs) hg hg' hb hw
  have hr' := hr.swap.swap_last
  have he' : ∀ t : Point, val t w = 0 ↔ t ∈ line p r := by
    have hl := line_unique (l := line x p) ⟨x,p,hr.pq,rfl⟩ (right_mem_line _ _)
      (show r ∈ line x p from hr.col) hr.qr
    rw [← hl]
    exact he
  by_cases hpe : p ∈ C ↔ p ∈ A
  · exact ha (same_bank hr' hC.1.1 hf.tri.1 hc hf.first hcw hA he' hpe hC hC')
  · obtain ⟨ht,hm⟩ := hf.tri.across_pair hf.first hf.second hr
    have hv' := (hA.flip ((he p).mpr (right_mem_line _ _))).flip ((he r).mpr hr.col)
    apply hd
    apply same_bank hr' hC.1.1 ht hc hm hcw hv' he' _ hC hC'
    rw [mem_flip hr.qr,mem_flip_self]
    tauto

theorem forced_bank (hr : Regular S p x r) (ha : A ∈ chambers S) (hb : B ∈ chambers S)
    (hra : r ∈ sides S A) (hrb : r ∈ sides S B)
    (hA : Weak S A v) (hB : Weak S B v) (hz : ∀ t : Point, val t v = 0 ↔ t ∈ line p x)
    (he : p ∈ A ↔ p ∈ B) (ha' : Good S (flip A r)) (hb' : ¬ Good S B) : A = B := by
  have hx := wall_sign ha hb hra hrb hr.p_mem hr.pr.symm he hr.q_mem hr.qr hr.swap_last.swap.col
  have hh (t : Point) (hne : t ≠ r) : t ∈ A ↔ t ∈ B := by
    by_cases ht : t ∈ S
    · by_cases hl : t ∈ line p x
      · rcases ((hr.mem_iff ht).mp hl) with rfl | rfl | h
        exacts [he,hx,(hne h).elim]
      have hn := mt (hz t).mp hl
      exact (hA.sign ht hn).trans (hB.sign ht hn).symm
    exact iff_of_false (fun h => ht ((mem_chambers.mp ha).1 h))
      (fun h => ht ((mem_chambers.mp hb).1 h))
  by_cases h : r ∈ A ↔ r ∈ B
  · ext t
    rcases eq_or_ne t r with rfl|hne
    · exact h
    · exact hh t hne
  · have heq : flip A r = B := by
      ext t
      rcases eq_or_ne t r with rfl|hne
      · rw [mem_flip_self]
        tauto
      · rw [mem_flip hne]
        exact hh t hne
    exact (hb' (heq ▸ ha')).elim

theorem bank_conflict (hr : Regular S p x r)
    (ha : Tri S A) (hp : p ∈ sides S A) (hra : r ∈ sides S A)
    (hg : Good S (flip A r)) (hn : ¬ Tri S (flip A p))
    (hb : Tri S B) (hp' : p ∈ sides S B) (hx' : x ∈ sides S B)
    (h₁ : ¬ Good S (flip B p)) (h₂ : ¬ Good S (flip B x))
    (hA : Weak S A v) (hB : Weak S B v) (hz : ∀ t : Point, val t v = 0 ↔ t ∈ line p x) :
    False := by
  by_cases he : p ∈ A ↔ p ∈ B
  · have heq := forced_bank hr ha.1 (flip_chamber hx') hra (hb.rotate hx' hp' hr.swap)
      hA (hB.flip ((hz x).mpr (right_mem_line _ _))) hz
      (he.trans (mem_flip hr.pq).symm) hg h₂
    rw [heq] at hp
    exact not_both hb.1 hx' hp' hr.swap hp
  · have he' : p ∈ A ↔ p ∈ flip B p := by rw [mem_flip_self]; tauto
    have heq := forced_bank hr ha.1 (flip_chamber hp') hra (hb.rotate hp' hx' hr)
      hA (hB.flip ((hz p).mpr (left_mem_line _ _))) hz he' hg h₁
    rw [heq,flip_flip] at hn
    exact hn hb

theorem bank_conflict_rays (hr : Regular S p x r)
    (ha : Tri S A) (hp : p ∈ sides S A) (hra : r ∈ sides S A)
    (hg : Good S (flip A r)) (hn : ¬ Tri S (flip A p))
    (hb : Tri S B) (hp' : p ∈ sides S B) (hx' : x ∈ sides S B)
    (h₁ : ¬ Good S (flip B p)) (h₂ : ¬ Good S (flip B x)) : False := by
  have hh : A ∈ atVertex S p (line p x) :=
    mem_filter.mpr ⟨ha.1,ha,hp,r,hra,hr.pr,
      (line_unique (l := line p x) ⟨p,x,hr.pq,rfl⟩ (left_mem_line _ _)
        (show r ∈ line p x from hr.col) hr.pr).symm⟩
  have he (a : Point) (ha : a ∈ sides S B) (hn : ¬ Good S (flip B a)) :
      ¬ Good S (flip (S \ B) a) := by
    rw [antipode_flip _ (sides_subset _ _ ha),good_antipode (flip_chamber ha)]
    exact hn
  have hv : ∀ t : Point, val t (opposite (cross p x)) = 0 ↔ t ∈ line p x :=
    fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]
  rcases vertex_ray hh hr.pq with hA|hA <;> rcases hb.vertex hp' hx' hr.pq with hB|hB
  · exact bank_conflict hr ha hp hra hg hn hb hp' hx' h₁ h₂ hA hB (fun _ => cross_zero)
  · have hB' := hB.antipode
    rw [show opposite (opposite (cross p x)) = cross p x by simp [opposite,mix]] at hB'
    exact bank_conflict hr ha hp hra hg hn hb.antipode (antipode_side hb.1 hp')
      (antipode_side hb.1 hx') (he _ hp' h₁) (he _ hx' h₂) hA hB' (fun _ => cross_zero)
  · exact bank_conflict hr ha hp hra hg hn hb.antipode (antipode_side hb.1 hp')
      (antipode_side hb.1 hx') (he _ hp' h₁) (he _ hx' h₂) hA hB.antipode hv
  · exact bank_conflict hr ha hp hra hg hn hb hp' hx' h₁ h₂ hA hB hv

theorem fees_exclusive (ha : A ∈ sideFees S r l) (hb : B ∈ baseFees S r l) : False := by
  obtain ⟨hm,_,hg,hn⟩ := mem_filter.mp ha
  obtain ⟨_,ht,hr,p,hp,hrp,he⟩ := mem_filter.mp hm
  obtain ⟨hm',hb'⟩ := mem_filter.mp hb
  obtain ⟨_,ht',a,b,ha',hbq,hu,he'⟩ := mem_filter.mp hm'
  subst l
  have hp' : p ∈ line r p := right_mem_line _ _
  have hg' := hn _ hp hrp hp'
  rw [← he'] at hp'
  rcases ((hu.mem_iff (sides_subset _ _ hp)).mp hp') with h|h|h
  · subst p
    exact bank_conflict_rays hu ht hp hr hg hg' ht' ha' hbq
      (hb' _ ha' (he' ▸ left_mem_line a b)) (hb' _ hbq (he' ▸ right_mem_line a b))
  · subst p
    exact bank_conflict_rays hu.swap ht hp hr hg hg' ht' hbq ha'
      (hb' _ hbq (he' ▸ right_mem_line a b)) (hb' _ ha' (he' ▸ left_mem_line a b))
  · exact hrp h.symm

theorem sideFees_le (hl : l ∈ tripleLines S) (hr : r ∈ pointsOn S l) :
    (sideFees S r l).card ≤ 4 := by
  let U := sideFees S r l
  let T := U.image (fun A => flip A r)
  have hs : T ⊆ atVertex S r l := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨hm,_,hg,_⟩ := mem_filter.mp hB
    obtain ⟨_,ht,hp,x,hx,hrx,he⟩ := mem_filter.mp hm
    subst l
    obtain ⟨p,hu⟩ := Regular.third (sides_subset _ _ hp) (sides_subset _ _ hx) hrx
      (mem_tripleLines.mp hl).2
    exact mem_filter.mpr ⟨hg.1.1,hg.1,flip_side hp,p,ht.rotate hp hx hu,hu.pr,
      (line_unique (l := line r x) ⟨r,x,hrx,rfl⟩ (left_mem_line _ _)
        (show p ∈ line r x from hu.col) hu.pr).symm⟩
  have hd : Disjoint U T := by
    apply disjoint_left.mpr
    intro A ha ht
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp ha).2.1 (mem_filter.mp hB).2.2.1
  have he : T.card = U.card := by
    apply card_image_of_injOn
    intro A _ B _ he
    simpa only [flip_flip] using congrArg (fun D => flip D r) he
  have hh : (U ∪ T).card ≤ 8 :=
    (card_le_card (union_subset (filter_subset _ _) hs)).trans
      (atVertex_le (mem_filter.mp hl).1 hr)
  rw [card_union_of_disjoint hd,he] at hh
  change U.card ≤ 4
  omega

theorem fees_le (hl : l ∈ tripleLines S) (hr : r ∈ pointsOn S l) :
    (fees S r l).card ≤ 4 := by
  by_cases hh : (sideFees S r l).Nonempty
  · obtain ⟨A,ha⟩ := hh
    have he : baseFees S r l = ∅ := eq_empty_of_forall_notMem fun _ hb => fees_exclusive ha hb
    rw [fees,he,empty_union]
    exact sideFees_le hl hr
  · rw [fees,not_nonempty_iff_eq_empty.mp hh,union_empty]
    exact (card_filter_le _ _).trans (requests_le S r l)

end Orchard.Dual

#print axioms Orchard.Dual.side_frozen
#print axioms Orchard.Dual.bank_conflict_rays
#print axioms Orchard.Dual.fees_exclusive
#print axioms Orchard.Dual.fees_le
