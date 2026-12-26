import research.phase86.Anchor
import research.phase86.HoleBatch

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

variable {ι α κ γ : Type*}

/-- A physical column at an anchor identifies its center. Only this function
on the real labels of actual source columns matters for the ledger. -/
def Realized (P : Finset α) (X Z : α → Finset ℝ) (decode : α → ℝ → κ)
    (src tgt : Finset ℤ) (idAt : ℤ → κ) : Prop :=
  ∃ p ∈ P, ∃ ch : Chart (X p) (Z p) src tgt,
    ∀ t ∈ src, decode p (ch.w t) = idAt t

theorem multi_anchor (I : Finset ι) (P : Finset α)
    (X Z : α → Finset ℝ) (decode : α → ℝ → κ)
    (src tgt : ι → Finset ℤ) (r : ι → ℕ) (idAt : ι → ℤ → κ)
    (load : ∀ q : κ, (I.filter fun i => ∃ t ∈ src i, idAt i t = q).card ≤ 6)
    (sizes : ∀ i ∈ I, 64*10^24 ≤ r i ∧ r i ≤ 10^24*(src i).card ∧
      r i ≤ 10^24*(tgt i).card ∧ ∀ t ∈ src i ∪ tgt i, |t| ≤ (r i:ℤ))
    (geo : ∀ i ∈ I, Realized P X Z decode (src i) (tgt i) (idAt i)) :
    (∑ i ∈ I, r i) ≤ charge (10^24) 512 * ∑ p ∈ P, (Z p).card := by
  have aux (i : I) : ∃ p ∈ P, ∃ ch : Chart (X p) (Z p) (src i) (tgt i),
        ∀ t ∈ src i, decode p (ch.w t) = idAt i t := geo i i.2
  choose tag ht wit using aux
  rw [← sum_attach,← sum_fiberwise_of_maps_to (s := I.attach) (g := tag) (t := P)
        (fun i _ => ht i),mul_sum]
  apply sum_le_sum
  intro p _
  let J := I.attach.filter fun i => tag i = p
  have for_p (j : J) : ∃ ch : Chart (X p) (Z p) (src j.val) (tgt j.val),
      ∀ t ∈ src j.val, decode p (ch.w t) = idAt j.val t := by
    have e : tag j.val = p := (mem_filter.mp j.2).2
    rw [← e]
    exact wit j.val
  choose ch hc using for_p
  refine chart_bound J (fun i : I => src i) (fun i : I => tgt i) (fun i : I => r i)
    ch (fun x => ?_) (by decide) (fun i _ => sizes i i.2) 512 charge_512
  apply le_trans _ (load (decode p x))
  apply card_le_card_of_injOn (fun j : J => j.val.val)
  · intro j hj
    obtain ⟨t,ht',eq⟩ := mem_image.mp (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨j.val.2,t,ht',(hc j t ht').symm.trans (congrArg _ eq)⟩
  · intro a _ b _ eq
    exact Subtype.ext (Subtype.ext eq)

open Hole

def FullCharts (P : Finset α) (X Z : α → Finset ℝ) (read : α → ℝ → γ × Pt)
    (g : γ) (T A : Finset Pt) (blocked : View → Pt → Prop) (h : ℕ) : Prop :=
  ∀ a ∈ A, ∀ R > h, ∀ k ∈ classes blocked T a R,
    Realized P X Z read (source T a R k) (target blocked T a R k)
      (fun t => (g,pointAt (a,k) t))

theorem batches (G : Finset γ) (A : γ → Finset Pt)
    (I : γ → Finset Idx) (r : γ → Idx → ℕ)
    (src tgt : γ → Idx → Finset ℤ)
    (P : Finset α) (X Z : α → Finset ℝ) (read : α → ℝ → γ × Pt)
    (cost : ∀ g ∈ G, (A g).card ≤ 300*10^20 * ∑ i ∈ I g, r g i)
    (load : ∀ g ∈ G, ∀ q : Pt, ((I g).filter fun i =>
      ∃ t ∈ src g i, pointAt i t = q).card ≤ 6)
    (size : ∀ g ∈ G, ∀ i ∈ I g, 64*10^24 ≤ r g i ∧ r g i ≤ 10^24*(src g i).card ∧
      r g i ≤ 10^24*(tgt g i).card ∧ ∀ t ∈ src g i ∪ tgt g i, |t| ≤ (r g i:ℤ))
    (geo : ∀ g ∈ G, ∀ i ∈ I g, Realized P X Z read (src g i) (tgt g i)
      (fun t => (g,pointAt i t))) :
    (∑ g ∈ G, (A g).card) ≤
      (300*10^20*charge (10^24) 512) * ∑ p ∈ P, (Z p).card := by
  let U := G.biUnion fun g => (I g).image (Prod.mk g)
  have mem (q : γ × Idx) : q ∈ U ↔ q.1 ∈ G ∧ q.2 ∈ I q.1 := by
    constructor
    · intro h
      obtain ⟨g,hg,hi⟩ := mem_biUnion.mp h
      obtain ⟨i,hm,rfl⟩ := mem_image.mp hi
      exact ⟨hg,hm⟩
    · rintro ⟨hg,hi⟩
      exact mem_biUnion.mpr ⟨q.1,hg,mem_image.mpr ⟨q.2,hi,rfl⟩⟩
  have ld (z : γ × Pt) : (U.filter fun q =>
      ∃ t ∈ src q.1 q.2, (q.1,pointAt q.2 t) = z).card ≤ 6 := by
    rcases z with ⟨g,y⟩
    by_cases hg : g ∈ G
    · apply le_trans _ (load g hg y)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨a,i⟩ hi
        obtain ⟨hq,t,ht,he⟩ := mem_filter.mp hi
        obtain ⟨rfl,hy⟩ := Prod.mk.inj he
        exact mem_filter.mpr ⟨((mem _).mp hq).2,t,ht,hy⟩
      · intro a ha b hb he
        obtain ⟨_,_,_,ea⟩ := mem_filter.mp ha
        obtain ⟨_,_,_,eb⟩ := mem_filter.mp hb
        exact Prod.ext ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm) he
    · by_contra! h
      obtain ⟨q,hq⟩ := card_pos.mp (lt_trans (by decide : 0 < 6) h)
      obtain ⟨hm,_,_,he⟩ := mem_filter.mp hq
      exact hg ((Prod.mk.inj he).1 ▸ ((mem q).mp hm).1)
  have total := multi_anchor U P X Z read (fun q => src q.1 q.2) (fun q => tgt q.1 q.2)
    (fun q => r q.1 q.2) (fun q t => (q.1,pointAt q.2 t))
    (fun z => by
      apply le_trans _ (ld z)
      apply card_le_card
      intro q hq
      simp only [mem_filter] at hq ⊢
      exact hq)
    (fun q hq => size q.1 ((mem q).mp hq).1 q.2 ((mem q).mp hq).2)
    (fun q hq => geo q.1 ((mem q).mp hq).1 q.2 ((mem q).mp hq).2)
  have h : (G : Set γ).PairwiseDisjoint fun g => (I g).image (Prod.mk g) := by
    intro g _ g' _ ne
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,e⟩ := mem_image.mp hv'
    exact ne (Prod.mk.inj e.symm).1
  unfold U at total
  rw [sum_biUnion h] at total
  have eq (g : γ) (_ : g ∈ G) :
      (∑ q ∈ (I g).image (Prod.mk g), r q.1 q.2) = ∑ i ∈ I g, r g i := by
    rw [sum_image (fun _ _ _ _ e => (Prod.mk.inj e).2)]
  rw [sum_congr rfl eq] at total
  apply (sum_le_sum cost).trans
  rw [← mul_sum, mul_assoc (300*10^20) (charge (10^24) 512)]
  exact Nat.mul_le_mul_left (300*10^20) total

theorem group_bound (G : Finset γ) (T A : γ → Finset Pt)
    (blocked : γ → View → Pt → Prop) (h : ℕ)
    (P : Finset α) (X Z : α → Finset ℝ) (read : α → ℝ → γ × Pt)
    (hh : 10^26 ≤ h) (grid : ∀ g ∈ G, ∀ a ∈ A g, boxAt a h ⊆ T g)
    (axis : ∀ g ∈ G, AxisLaw (T g) (blocked g))
    (realized : ∀ g ∈ G, FullCharts P X Z read g (T g) (A g) (blocked g) h) :
    (∑ g ∈ G, (A g).card) ≤
      (300*10^20*charge (10^24) 512) * ∑ p ∈ P, (Z p).card := by
  choose! B r sub disj rad cost load size using fun g hg =>
    group_classes (T g) (A g) h (blocked g) hh (grid g hg) (axis g hg)
  refine batches G A (fun g => indices (blocked g) (T g) (B g) (r g))
    (fun g i => r g i.1) (fun g i => source (T g) i.1 (r g i.1) i.2)
    (fun g i => target (blocked g) (T g) i.1 (r g i.1) i.2)
    P X Z read cost load size ?_
  intro g hg i hi
  obtain ⟨ha,hk⟩ := mem_indices.mp hi
  exact realized g hg i.1 (sub g hg ha) _ (rad g hg i.1 ha) _ hk

#print axioms multi_anchor
#print axioms batches
#print axioms group_bound

end
end OrchardAudit86.Anchor
