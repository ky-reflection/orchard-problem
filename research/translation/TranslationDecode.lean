import research.translation.TranslationAction

/-!
Recover the multiplication table on low-defect anchor pairs using only
exact triples. Once the pairs are supplied, ballots need no labels or chart.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Votes Gluing
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ : G} {P Q R : Point × Point} {x y z : Point}

def light (S W : Finset Point) (P : Point × Point) :=
  P.1 ∈ W ∧ P.2 ∈ W ∧ defectDegree S P.1 + defectDegree S P.2 ≤ 4

def delta (g : Point → G) (P : Point × Point) := g P.2 - g P.1

-- Orientation: the source x first meets the SECOND anchor.
def leg (S : Finset Point) (P : Point × Point) (x y : Point) :=
  ∃ t, Regular S P.2 x t ∧ Regular S P.1 y t

theorem leg.unique (a : leg S P x y) (b : leg S P x z) : y = z := by
  obtain ⟨t,h₁,h₂⟩ := a
  obtain ⟨r,k₁,k₂⟩ := b
  obtain rfl := h₁.unique k₁
  exact h₂.swap_last.unique k₂.swap_last

def triangle (S : Finset Point) (P Q R : Point × Point) :=
  S.filter fun x => ∃ y z, leg S P x y ∧ leg S Q y z ∧ leg S R x z

def usable (S W : Finset Point) (P : Point × Point) :=
  W.filter fun x => ∃ t ∈ W, ∃ y ∈ W, Regular S P.2 x t ∧ Regular S P.1 y t

namespace Chart
variable (C : Chart S W κ g)
include C

theorem representatives (h : G) :
    h ∈ C.group ↔ ∃ P, light S W P ∧ delta g P = h := by
  constructor
  · intro hh
    obtain ⟨a,ha,b,hb,he,hcost⟩ := C.cheap hh
    exact ⟨(a,b),⟨ha,hb,hcost⟩,by simp [delta,he]⟩
  rintro ⟨P,⟨ha,hb,hcost⟩,rfl⟩
  have := C.support ha hb (show g P.2 = g P.1 + delta g P by unfold delta; abel)
  have := C.size
  have := C.large
  change S.card < 2 * (Votes.domain W g (delta g P)).card
  omega

theorem usable_size (hP : light S W P) : W.card ≤ (usable S W P).card + 220 := by
  obtain ⟨ha,hb,hd⟩ := hP
  let A := miss S W P.1
  let B := miss S W P.2
  have hsub : W ⊆ usable S W P ∪ pull S W P.2 A ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_right _ h
    obtain ⟨t,ht,he⟩ := show ∃ t ∈ W, Regular S P.2 x t from
      by_contra fun hn => h (mem_filter.mpr ⟨hx,hn⟩)
    by_cases h' : t ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,t,h',he⟩))
    obtain ⟨y,hy,hr⟩ := show ∃ y ∈ W, Regular S P.1 t y from
      by_contra fun hn => h' (mem_filter.mpr ⟨ht,hn⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,t,ht,y,hy,he,hr.swap_last⟩))
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le (usable S W P) (pull S W P.2 A)
  have := pull_le S W P.2 A
  have := miss_le C.sub ha
  have := miss_le C.sub hb
  have := C.gap
  unfold A B at *
  omega

theorem read {T : Equiv.Perm Point} (hP : light S W P)
    (ht : Shift W g (delta g P) T) (hx : x ∈ usable S W P) :
    leg S P x (T x) ∧ Parallel S W P.1 P.2 x (T x) ∧ g (T x) = g x + delta g P := by
  obtain ⟨hx,t,ht',y,hy,h₁,h₂⟩ := mem_filter.mp hx
  have hp : Parallel S W P.1 P.2 x y :=
    .bridge hP.1 hP.2.1 hx hy ht' h₂ h₁
  have he : g y = g x + delta g P := by
    unfold delta
    linear_combination (norm := abel) hp.sound C.model (Subset.refl _)
  rw [ht _ hx _ hy he]
  exact ⟨⟨t,h₁,h₂⟩,hp,he⟩

theorem same_step (hP : light S W P) (hQ : light S W Q) :
    Parallel S W P.1 P.2 Q.1 Q.2 ↔ delta g P = delta g Q := by
  constructor
  · intro h
    unfold delta
    linear_combination (norm := abel) -h.sound C.model (Subset.refl _)
  intro he
  obtain ⟨T,_,ht⟩ := extend C.model C.sub (delta g P)
  have h₁ := C.usable_size hP
  have h₂ := C.usable_size hQ
  have h₃ := card_union_add_card_inter (usable S W P) (usable S W Q)
  have h₄ := card_le_card (show usable S W P ∪ usable S W Q ⊆ W from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have := C.large
  have := C.size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (usable S W P ∩ usable S W Q).card by omega)
  obtain ⟨hp,hq⟩ := mem_inter.mp hx
  exact (C.read hP ht hp).2.1.trans (C.read hQ (he ▸ ht : Shift W g (delta g Q) T) hq).2.1.symm

theorem ballot_support (hP : light S W P) {T : Equiv.Perm Point}
    (ht : Shift W g (delta g P) T) :
    S.card ≤ (major S P.1 P.2 T).card + 368 := by
  obtain ⟨ha,hb,hc⟩ := hP
  have := C.gap
  have := amplify C.sub C.model ha hb ht C.budget C.large (by omega) (by omega)
  omega

-- The tested set of sources is the full S. Incorrect sums may still
-- receive isolated votes from paths leaving W.
theorem decode (hP : light S W P) (hQ : light S W Q) (hR : light S W R) :
    (delta g P + delta g Q = delta g R → S.card ≤ (triangle S P Q R).card + 767) ∧
    (delta g P + delta g Q ≠ delta g R → (triangle S P Q R).card ≤ 767) := by
  obtain ⟨T,hT,ht⟩ := extend C.model (Subset.refl W) (delta g P)
  obtain ⟨U,_,hu⟩ := extend C.model (Subset.refl W) (delta g Q)
  obtain ⟨V,_,hv⟩ := extend C.model (Subset.refl W) (delta g R)
  let A := usable S W P
  let B := usable S W Q
  let F := usable S W R
  let B' := W.filter fun x => T x ∈ B
  have hi : W.image T = W := eq_of_subset_of_card_le (image_subset_iff.mpr hT)
    (by rw [card_image_of_injective _ T.injective])
  have hb : B'.card = B.card := by
    have he : B'.image T = B := by
      ext y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hx).2
      intro hy
      have hy' : y ∈ W.image T := hi.symm ▸ (show y ∈ W from (mem_filter.mp hy).1)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    rw [← he,card_image_of_injective _ T.injective]
  let L := (A ∩ B') ∩ F
  have hL : S.card ≤ L.card + 767 := by
    have hA : W.card ≤ A.card + 220 := C.usable_size hP
    have hB : W.card ≤ B.card + 220 := C.usable_size hQ
    have hF : W.card ≤ F.card + 220 := C.usable_size hR
    have := card_union_add_card_inter A B'
    have := card_union_add_card_inter (A ∩ B') F
    have := card_le_card (show A ∪ B' ⊆ W from union_subset (filter_subset _ _) (filter_subset _ _))
    have := card_le_card (show A ∩ B' ∪ F ⊆ W from
      union_subset (inter_subset_right.trans (filter_subset _ _)) (filter_subset _ _))
    have := C.size
    unfold L
    omega
  have hw : L ⊆ W := inter_subset_right.trans (filter_subset _ _)
  have agree (x : Point) (hx : x ∈ L) :
      x ∈ triangle S P Q R ↔ delta g P + delta g Q = delta g R := by
    obtain ⟨hx',hr⟩ := mem_inter.mp hx
    obtain ⟨hp,hq⟩ := mem_inter.mp hx'
    obtain ⟨l₁,_,e₁⟩ := C.read hP ht hp
    obtain ⟨l₂,u,e₂⟩ := C.read hQ hu (mem_filter.mp hq).2
    obtain ⟨l₃,v,e₃⟩ := C.read hR hv hr
    have he : U (T x) = V x ↔ delta g P + delta g Q = delta g R := by
      rw [← C.model.inj.eq_iff u.ends.2.2.2 v.ends.2.2.2,e₂,e₁,e₃,add_assoc,add_right_inj]
    constructor
    · intro hh
      obtain ⟨_,y,z,f₁,f₂,f₃⟩ := mem_filter.mp hh
      have hxy := f₁.unique l₁
      rw [hxy] at f₂
      exact he.mp ((l₂.unique f₂).trans (f₃.unique l₃))
    intro e
    rw [← he.mpr e] at l₃
    exact mem_filter.mpr ⟨C.sub (hw hx),_,_,l₁,l₂,l₃⟩
  constructor
  · intro e
    have := card_le_card (show L ⊆ triangle S P Q R from fun x hx => (agree x hx).mpr e)
    omega
  intro hn
  have hsub : triangle S P Q R ⊆ S \ L := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun he => hn ((agree x he).mp hx)⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset (hw.trans C.sub)] at this
  omega

theorem majority_sum (hP : light S W P) (hQ : light S W Q) (hR : light S W R) :
    S.card < 2 * (triangle S P Q R).card ↔ delta g P + delta g Q = delta g R := by
  have := C.large
  obtain ⟨hp,hn⟩ := C.decode hP hQ hR
  by_cases h : delta g P + delta g Q = delta g R
  · exact iff_of_true (by have := hp h; omega) h
  exact iff_of_false (by have := hn h; omega) h

#print axioms majority_sum
end Chart
#print axioms Chart.same_step
#print axioms Chart.ballot_support
end Orchard.RealRows.Translations
