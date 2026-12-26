import research.phase86.GPCenters
import research.translation.Phase7Traces
import research.phase86.PacketBox

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

variable {S : Finset Point} {F : Finset (Finset Point)} {k m L : ℕ} {R : SlotsOf}

theorem hull_supports {Y : Finset Point} (hF : ∀ X ∈ F, Support S X)
    (hm : ∀ X ∈ F, k ≤ (X ∩ Y).card)
    (hk : 10 ≤ k) (hy : 18*Y.card ≤ k^2) : F.card*k ≤ 2*Y.card := by
  let T := S ∩ Y
  let cut := fun X : Finset Point => X ∩ Y
  have inj : Set.InjOn cut ↑F := by
    intro X hx Z hz he
    by_contra hne
    have hh := (hF X hx).nine (hF Z hz) hne
    have sub : X ∩ Y ⊆ X ∩ Z := by
      intro p hp
      have h' : p ∈ cut X := hp
      rw [he] at h'
      exact mem_inter.mpr ⟨(mem_inter.mp hp).1,(mem_inter.mp h').1⟩
    have hbad := (hm X hx).trans ((card_le_card sub).trans hh)
    omega
  have cap : ∀ X ∈ F.image cut, Support T X ∧ k ≤ X.card := by
    intro U hu
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    refine ⟨?_,hm X hx⟩
    rcases hF X hx with ⟨C,rfl⟩|⟨Q,hq,rfl⟩
    · refine .inl ⟨C,?_⟩
      ext p
      simp only [cut,T,mem_inter,mem_zeroSet]
      tauto
    · refine .inr ⟨Q,hq,?_⟩
      ext p
      simp only [cut,T,Quad.trace,mem_filter,mem_inter]
      tauto
  have sub : T.card ≤ Y.card := card_le_card inter_subset_right
  have cost := support_large_card_le cap ((Nat.mul_le_mul_left _ sub).trans hy)
  rw [card_image_of_injOn inj,Nat.mul_comm k] at cost
  exact cost.trans (Nat.mul_le_mul_left _ sub)

def pairCost (m L : ℕ) := (16*(L+1))*(3*m)

def Chosen (S : Finset Point) (R : SlotsOf) (m L k : ℕ)
    (Q : Finset Point → Point → Finset Point) (X : Finset Point) (p : Point) :=
  ∃ z D T, Block (R X) X p z D m L T ∧ Clean S z D ∧ Plenty T (radial z) (Q X p) k

theorem packet_pairs {Q : Finset Point → Point → Finset Point}
    (hF : ∀ X ∈ F, Support S X) (hs : ∀ X ∈ F, Slots X (R X))
    (hq : ∀ X ∈ F, ∀ p ∈ launch S R m L X, Chosen S R m L k Q X p)
    (hk : 10 ≤ k) (hy : 18*(8*(L+1)) ≤ k^2)
    (a b : Point) (hab : a.1 < b.1) :
    ((origins F (launch S R m L)).filter fun e =>
      a ∈ Q e.1 e.2 ∧ b ∈ Q e.1 e.2).card ≤ pairCost m L := by
  let U := (origins F (launch S R m L)).filter fun e => a ∈ Q e.1 e.2 ∧ b ∈ Q e.1 e.2
  let G := U.image Prod.fst
  have sub : G ⊆ F := by
    intro X hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (origin_mem.mp (mem_filter.mp he).1).1
  obtain ⟨Y,hsz,hY⟩ := universal_hull S L hab
  have dense (X : Finset Point) (hx : X ∈ G) : k ≤ (X ∩ Y).card := by
    obtain ⟨⟨X,p⟩,he,rfl⟩ := mem_image.mp hx
    obtain ⟨he,ha,hb⟩ := mem_filter.mp he
    obtain ⟨hx,hp⟩ := origin_mem.mp he
    obtain ⟨z,D,T,ht,hc,hw⟩ := hq X hx p hp
    have inc := hY T X (R X) p z D m ht hc (hw.1 ha) (hw.1 hb)
    apply (hw.2.2 a ha b hb hab).trans
    apply card_le_card
    intro x hm
    obtain ⟨hx',hbox⟩ := mem_filter.mp hm
    exact mem_inter.mpr ⟨ht.sub hx',inc (mem_filter.mpr ⟨(hF X hx).sub (ht.sub hx'),hbox⟩)⟩
  have count := hull_supports (fun X hx => hF X (sub hx)) dense hk
    ((Nat.mul_le_mul_left 18 hsz).trans hy)
  have hsize : G.card ≤ 16*(L+1) := by
    apply (Nat.le_mul_of_pos_right G.card (by omega : 0 < k)).trans
    exact count.trans (by omega)
  have per (X) (hx : X ∈ G) : (U.filter fun e => e.1 = X).card ≤ 3*m := by
    have avail (p) (hp : p ∈ launch S R m L X) :
        ∃ z D T, Block (R X) X p z D m L T ∧ Q X p ⊆ T := by
      obtain ⟨z,D,T,ht,_,hw⟩ := hq X (sub hx) p hp
      exact ⟨z,D,T,ht,hw.1⟩
    apply le_trans _ ((hs _ (sub hx)).pairs avail a b)
    apply card_le_card_of_injOn Prod.snd
    · intro e hentry
      obtain ⟨hu,eq⟩ := mem_filter.mp hentry
      obtain ⟨he,ha,hb⟩ := mem_filter.mp hu
      subst X
      exact mem_filter.mpr ⟨(origin_mem.mp he).2,ha,hb⟩
    · intro e he f hf eq
      exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq
  exact (pay_const U G Prod.fst (3*m) (fun e he => mem_image_of_mem _ he) per).trans
    (Nat.mul_le_mul_right _ hsize)

theorem get_packets (hF : ∀ X ∈ F, Support S X) (hs : ∀ X ∈ F, Slots X (R X))
    (hk : 10 ≤ k) (hy : 18*(8*(L+1)) ≤ k^2) :
    ∃ Q, Packets S F (launch S R (10^6*k) L) Q (3*(10^6*k)) (pairCost (10^6*k) L) := by
  let m := 10^6*k
  have pick (X : Finset Point) (hx : X ∈ F) (p : Point) (hp : p ∈ launch S R m L X) :
      ∃ Q, ∃ z D T, Block (R X) X p z D m L T ∧ Clean S z D ∧ Plenty T (radial z) Q k := by
    obtain ⟨_,z,D,T,ht,hc⟩ := mem_filter.mp hp
    obtain ⟨Q,hq⟩ := ht.select (hs X hx) (hF X hx).sub hc (by omega)
    exact ⟨Q,z,D,T,ht,hc,hq⟩
  choose! Q hq using pick
  refine ⟨Q,hF,?_,?_,?_,?_,packet_pairs hF hs hq hk hy⟩
  · intro X hx p hp
    obtain ⟨_,_,_,_,_,hw⟩ := hq X hx p hp
    exact hw.2.1
  · intro X hx p hp
    obtain ⟨_,_,_,ht,_,hw⟩ := hq X hx p hp
    exact hw.1.trans ht.sub
  · intro X hx p hp
    obtain ⟨_,_,_,ht,_,hw⟩ := hq X hx p hp
    exact ((ht.sectionOf (hs X hx)).subset hw.1).inj
  · intro X hx x
    apply (hs X hx).load (L := L) _ x
    intro p hp
    obtain ⟨z,D,T,ht,_,hw⟩ := hq X hx p hp
    exact ⟨z,D,T,ht,hw.1⟩

#print axioms hull_supports
#print axioms packet_pairs
#print axioms get_packets
end
end OrchardAudit86.GP.Arc
