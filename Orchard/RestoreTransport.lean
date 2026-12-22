import Orchard.Chart
import Orchard.Restore

/-!
# Transport of defects through a common affine chart

An injection preserving all collinear triples preserves exact line sizes
on the original point set. In particular it transports the induced
defect graph, including defects witnessed by points outside the block.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Restoration

variable {S B W : Finset Point} {p q : Point} {f : Point → Point}

structure Transport (S : Finset Point) (f : Point → Point) : Prop where
  inj : Set.InjOn f ↑S
  collinear : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, Collinear (f p) (f q) (f r) ↔ Collinear p q r

namespace Transport

variable (h : Transport S f)
include h

theorem size : (S.image f).card = S.card := card_image_of_injOn h.inj

theorem count (hp : p ∈ S) (hq : q ∈ S) :
    (pointsOn (S.image f) (line (f p) (f q))).card = (pointsOn S (line p q)).card := by
  have he : pointsOn (S.image f) (line (f p) (f q)) = (pointsOn S (line p q)).image f := by
    ext x
    rw [mem_pointsOn, mem_image, mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hc⟩
      exact ⟨a, mem_pointsOn.mpr ⟨ha, (h.collinear p hp q hq a ha).mp hc⟩, rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨ha, hc⟩ := mem_pointsOn.mp ha
      exact ⟨⟨a,ha,rfl⟩, (h.collinear p hp q hq a ha).mpr hc⟩
  rw [he]
  exact card_image_of_injOn (h.inj.mono (show (↑(pointsOn S (line p q)) : Set Point) ⊆ ↑S from
    fun _ hm => (mem_pointsOn.mp hm).1))

theorem triple (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    line (f p) (f q) ∈ tripleLines (S.image f) ↔ line p q ∈ tripleLines S := by
  have hn : f p ≠ f q := fun he => hne (h.inj hp hq he)
  rw [mem_tripleLines, mem_tripleLines, h.count hp hq]
  exact ⟨fun ht => ⟨⟨_, _, hne, rfl⟩, ht.2⟩, fun ht => ⟨⟨_, _, hn, rfl⟩, ht.2⟩⟩

theorem triples_eq : triples (S.image f) = triples S := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [six_mul_triples, six_mul_triples]
  symm
  apply card_bij (fun a _ => (f a.1, f a.2))
  · intro a ha
    obtain ⟨hp, hq, hn, hl⟩ := mem_linePairs.mp ha
    exact mem_linePairs.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq,
      fun he => hn (h.inj hp hq he), (h.triple hp hq hn).mpr hl⟩
  · intro a ha b hb he
    obtain ⟨hp,hq,_⟩ := mem_linePairs.mp ha
    obtain ⟨hr,hs,_⟩ := mem_linePairs.mp hb
    exact Prod.ext (h.inj hp hr (congrArg Prod.fst he)) (h.inj hq hs (congrArg Prod.snd he))
  · rintro ⟨p,q⟩ ha
    obtain ⟨hp,hq,hn,hl⟩ := mem_linePairs.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show p ∈ S.image f from hp)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show q ∈ S.image f from hq)
    have hne : x ≠ y := fun e => hn (congrArg f e)
    exact ⟨(x,y), mem_linePairs.mpr ⟨hx,hy,hne,(h.triple hx hy hne).mp hl⟩, rfl⟩

theorem defects_eq (hb : B ⊆ S) :
    (defectBlock (S.image f) (B.image f) (B.image f)).card = (defectBlock S B B).card := by
  symm
  apply card_bij (fun a _ => (f a.1, f a.2))
  · intro a ha
    obtain ⟨hd,hp,hq⟩ := mem_defectBlock.mp ha
    obtain ⟨hp',hq',hn,hc⟩ := mem_defectPairs.mp hd
    refine mem_defectBlock.mpr ⟨mem_defectPairs.mpr ⟨mem_image_of_mem _ hp',
      mem_image_of_mem _ hq', fun he => hn (h.inj hp' hq' he), ?_⟩,
      mem_image_of_mem _ hp, mem_image_of_mem _ hq⟩
    exact (h.count hp' hq').trans_ne hc
  · intro a ha b hb' he
    obtain ⟨_,hp,hq⟩ := mem_defectBlock.mp ha
    obtain ⟨_,hr,hs⟩ := mem_defectBlock.mp hb'
    exact Prod.ext (h.inj (hb hp) (hb hr) (congrArg Prod.fst he))
      (h.inj (hb hq) (hb hs) (congrArg Prod.snd he))
  · rintro ⟨p,q⟩ ha
    obtain ⟨hd,hp,hq⟩ := mem_defectBlock.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show p ∈ B.image f from hp)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show q ∈ B.image f from hq)
    obtain ⟨_,_,hn,hc⟩ := mem_defectPairs.mp hd
    refine ⟨(x,y), mem_defectBlock.mpr ⟨mem_defectPairs.mpr ⟨hb hx, hb hy,
      fun e => hn (congrArg f e), ?_⟩, hx, hy⟩, rfl⟩
    exact (h.count (hb hx) (hb hy)).symm.trans_ne hc

theorem violates (hv : Violates S) : Violates (S.image f) := by
  rw [Violates, h.size, h.triples_eq]
  exact hv

end Transport

open Homogeneous

def chartMap (u v : ℝ) (p : Point) : Point := (lift p).affine u v

theorem chart_transport {u v : ℝ} (hs : ∀ x ∈ S, (lift x).den u v ≠ 0) :
    Transport S (chartMap u v) where
  inj := by
    intro p hp q hq he
    obtain ⟨c, _, hc⟩ := (affine_eq_iff (hs _ hp) (hs _ hq)).mp he
    have h : 1 = c := by simpa [lift, scale] using congrArg Homogeneous.z hc
    rw [← h] at hc
    exact Prod.ext (by simpa [lift, scale] using congrArg Homogeneous.x hc)
      (by simpa [lift, scale] using congrArg Homogeneous.y hc)
  collinear := by
    intro p hp q hq r hr
    unfold chartMap
    rw [collinear_affine_iff (hs _ hp) (hs _ hq) (hs _ hr), det_lift, sub_eq_zero]
    rfl

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {g : Point → G}

theorem labelled_defects (h : GroupModel W κ g) (C : Finset G) :
    let A := W.image g
    let B := retained W g C
    (defectBlock S B B).card =
      (labelledDefects S W g ∩ ((A ∩ C) ×ˢ (A ∩ C))).card := by
  intro A B
  have hb : B ⊆ W := retained_subset W g C
  apply card_bij (fun a _ => (g a.1, g a.2))
  · intro a ha
    obtain ⟨hd,hp,hq⟩ := mem_defectBlock.mp ha
    refine mem_inter.mpr ⟨mem_image.mpr ⟨a, mem_defectBlock.mpr
      ⟨hd, hb hp, hb hq⟩, rfl⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_inter.mpr ⟨mem_image_of_mem _ (hb hp), (mem_filter.mp hp).2⟩
    · exact mem_inter.mpr ⟨mem_image_of_mem _ (hb hq), (mem_filter.mp hq).2⟩
  · intro a ha b hb' he
    obtain ⟨_,hp,hq⟩ := mem_defectBlock.mp ha
    obtain ⟨_,hr,hs⟩ := mem_defectBlock.mp hb'
    exact Prod.ext (h.inj (hb hp) (hb hr) (congrArg Prod.fst he))
      (h.inj (hb hq) (hb hs) (congrArg Prod.snd he))
  · intro z hz
    obtain ⟨hd,hz⟩ := mem_inter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨hd,hp,hq⟩ := mem_defectBlock.mp ha
    obtain ⟨hp',hq'⟩ := mem_product.mp hz
    exact ⟨a, mem_defectBlock.mpr ⟨hd, mem_filter.mpr ⟨hp, (mem_inter.mp hp').2⟩,
      mem_filter.mpr ⟨hq, (mem_inter.mp hq').2⟩⟩, rfl⟩

end Orchard.Restoration

#print axioms Orchard.Restoration.Transport.triples_eq
#print axioms Orchard.Restoration.Transport.defects_eq
#print axioms Orchard.Restoration.chart_transport
#print axioms Orchard.Restoration.labelled_defects
