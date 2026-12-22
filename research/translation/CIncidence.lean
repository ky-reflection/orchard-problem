import research.translation.TheoremC
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-! A sufficient replacement for a general incidence theorem. The geometric
input is a cover by small blocks with bounded total visits. Everything
after such a cover is finite, including the large-n quantifiers. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
variable {S X Y : Finset Point} {F : Finset (Finset Point)} {q : ℕ}

theorem Support.sub (h : Support S X) : X ⊆ S := by
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact filter_subset _ _

theorem Support.nine (hx : Support S X) (hy : Support S Y) (hne : X ≠ Y) :
    (X ∩ Y).card ≤ 9 := by
  rcases hx with ⟨C,rfl⟩|⟨Q,hq,rfl⟩ <;> rcases hy with ⟨D,rfl⟩|⟨P,hp,rfl⟩
  · have diff : OrchardPlane.differentForms C.F D.F := by
      by_contra h
      apply hne
      ext p
      rw [mem_zeroSet, mem_zeroSet,(proportional_iff.mpr h).zero_iff p]
    have he := OrchardPlane.affine_nine OrchardPlane.many_ordered C.full C.noLine D.full diff
      (zeroSet S C.F ∩ zeroSet S D.F).toList (nodup_toList _) (by
        intro p h
        obtain ⟨a,b⟩ := mem_inter.mp (mem_toList.mp h)
        exact ⟨(mem_zeroSet.mp a).2,(mem_zeroSet.mp b).2⟩)
    rwa [length_toList] at he
  · apply le_trans _ (by decide : 6 ≤ 9)
    apply Quad.six C.full C.noLine hp.nonzero
    intro p h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨(mem_zeroSet.mp a).2,(Quad.mem_trace.mp b).2⟩
  · apply le_trans _ (by decide : 6 ≤ 9)
    apply Quad.six D.full D.noLine hq.nonzero
    intro p h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨(mem_zeroSet.mp b).2,(Quad.mem_trace.mp a).2⟩
  · have diff : ∃ p, ¬ (P.On p ↔ Q.On p) := by
      by_contra! h
      apply hne
      ext p
      rw [Quad.mem_trace,Quad.mem_trace,h]
    apply le_trans _ (by decide : 4 ≤ 9)
    apply hq.common_le_four hp diff
    intro p h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨(Quad.mem_trace.mp a).2,(Quad.mem_trace.mp b).2⟩

/-- Within one block most visitors can account for at most nine points. -/
theorem block_bound (hf : ∀ X ∈ F, Support S X) (B : Finset Point) :
    ∑ X ∈ F, (X ∩ B).card ≤ 9*F.card + B.card^11 := by
  let G := F.filter fun X => 10 ≤ (X ∩ B).card
  have sub : G ⊆ F := filter_subset _ _
  have cut (X) (h : X ∈ G) := exists_subset_card_eq (mem_filter.mp h).2
  choose f hs he using cut
  have hg : G.card ≤ (B.powersetCard 10).card := by
    apply card_le_card_of_injective (f := fun x : G =>
      (⟨f x x.2,mem_powersetCard.mpr ⟨(hs x x.2).trans inter_subset_right,he x x.2⟩⟩ :
        B.powersetCard 10))
    intro x y eq
    have e : f x x.2 = f y y.2 := congrArg Subtype.val eq
    apply Subtype.ext
    by_contra ne
    have h := (hf _ (sub x.2)).nine (hf _ (sub y.2)) ne
    have le : f x x.2 ⊆ x.val ∩ y.val := subset_inter
      ((hs x x.2).trans inter_subset_left) (by rw [e]; exact (hs y y.2).trans inter_subset_left)
    have := (card_le_card le).trans h
    rw [he] at this
    omega
  rw [card_powersetCard] at hg
  have hc : ∑ X ∈ G, (X ∩ B).card ≤ G.card * B.card :=
    sum_le_card_nsmul _ _ _ (fun _ _ => card_le_card inter_subset_right)
  have lo : ∑ X ∈ F \ G, (X ∩ B).card ≤ (F \ G).card * 9 := by
    apply sum_le_card_nsmul
    intro X hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun bad => b (mem_filter.mpr ⟨a,bad⟩)
  have c := hc.trans (Nat.mul_le_mul_right B.card (hg.trans (Nat.choose_le_pow _ _)))
  rw [← sum_sdiff sub,pow_succ B.card 10]
  have := card_le_card (sdiff_subset (s := F) (t := G))
  omega

def Blocks (F : Finset (Finset Point)) (q : ℕ) : Prop :=
  ∃ (I : Finset ℕ) (B : ℕ → Finset Point) (V : ℕ → Finset (Finset Point)),
    I.card ≤ q^973 ∧ (∀ i ∈ I, (B i).card ≤ q^30) ∧
    (∀ i ∈ I, V i ⊆ F) ∧ (∑ i ∈ I, (V i).card) ≤ q^1485 ∧
    ∀ X ∈ F, ∀ p ∈ X, ∃ i ∈ I, X ∈ V i ∧ p ∈ B i

theorem blocks_count (hf : ∀ X ∈ F, Support S X) (hb : Blocks F q) :
    ∑ X ∈ F, X.card ≤ 9*q^1485 + q^1303 := by
  obtain ⟨I,B,V,hI,hB,hV,hc,hcover⟩ := hb
  have hle (X) (hx : X ∈ F) :
      X.card ≤ ∑ i ∈ I, if X ∈ V i then (X ∩ B i).card else 0 := by
    let U := fun i => if X ∈ V i then X ∩ B i else ∅
    have sub : X ⊆ I.biUnion U := by
      intro p hp
      obtain ⟨i,hi,hv,hp'⟩ := hcover X hx p hp
      exact mem_biUnion.mpr ⟨i,hi,by simpa only [U,ite_eq_left hv] using mem_inter.mpr ⟨hp,hp'⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    unfold U
    split <;> simp
  apply (sum_le_sum hle).trans
  rw [sum_comm]
  have hi (i) (h : i ∈ I) :
      (∑ X ∈ F, if X ∈ V i then (X ∩ B i).card else 0) ≤ 9*(V i).card + (q^30)^11 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hV i h)]
    exact (block_bound (fun X hx => hf X (hV i h hx)) (B i)).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_left (hB i h) _) _)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hc)
  exact (Nat.mul_le_mul_right _ hI).trans (by rw [← pow_mul,← pow_add])

/-- Only families of this one size in one richness window are needed.
No complement, budget, or strip information is supplied to the cover. -/
def BlockGoal : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (S : Finset Point) (F : Finset (Finset Point)),
    S.card ≤ q^1001 → F.card = q^990 →
    (∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503) → Blocks F q

private theorem block_absurd (hq : 11 ≤ q) (hf : F.card = q^990)
    (h : ∀ X ∈ F, Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503)
    (hb : Blocks F q) : False := by
  have hi := blocks_count (fun X hx => (h X hx).1) hb
  have lo : ∑ _X ∈ F, q^499 ≤ ∑ X ∈ F, X.card := sum_le_sum (fun X hx => (h X hx).2.1)
  rw [sum_const,smul_eq_mul,hf,← pow_add] at lo
  have hpos : 0 < q := by omega
  have he : 10 * q^1485 < q^(990+499) := by
    have hlt := Nat.mul_lt_mul_of_pos_right (show 10 < q by omega) (pow_pos hpos 1485)
    rw [← pow_succ'] at hlt
    exact hlt.trans_le (Nat.pow_le_pow_right hpos (by decide))
  have := Nat.pow_le_pow_right hpos (show 1303 ≤ 1485 by decide)
  omega

theorem scale_window {n t : ℕ} (hn : t^1000 ≤ n) (ht : 2^1000 ≤ t) :
    ∃ q : ℕ, t ≤ q ∧ q^1000 ≤ n ∧ n ≤ q^1001 := by
  let I := (range (n+1)).filter fun j => j^1000 ≤ n
  have lt : t ≤ n := (Nat.le_self_pow (by decide : 1000 ≠ 0) t).trans hn
  have he : t ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  let q := I.max' ⟨t,he⟩
  have hq : t ≤ q := le_max' _ _ he
  refine ⟨q,hq,(mem_filter.mp (max'_mem I ⟨t,he⟩)).2,?_⟩
  have hu : n < (q+1)^1000 := by
    by_contra! ha
    have h : q+1 ≤ n := (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans ha
    have hm : q+1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
    exact Nat.not_succ_le_self q (le_max' I _ hm)
  have h1 : 0 < q := lt_of_lt_of_le (pow_pos (by decide : (0:ℕ) < 2) 1000) (ht.trans hq)
  apply hu.le.trans
  apply (Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) _).trans
  rw [mul_pow, pow_succ' q 1000]
  exact Nat.mul_le_mul_right _ (ht.trans hq)

private theorem bounds (hq : 203 ≤ q) (lo : q^1000 ≤ S.card) (hi : S.card ≤ q^1001)
    (hr : InRange S) (hl : Long S X.card) (hc : X.card ≤ 203 * budget S) :
    q^499 ≤ X.card ∧ X.card ≤ q^503 := by
  have qp : 0 < q := by omega
  have hn := lt_of_lt_of_le (pow_pos qp 1000) lo
  constructor
  · apply (Nat.pow_le_pow_iff_left (show 5000 ≠ 0 by decide)).mp
    apply le_trans _ ((Nat.pow_le_pow_left lo 2499).trans hl)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right qp (by decide)
  have h : budget S ≤ q^502 := by
    rw [ceiling hn (Nat.one_le_pow _ _ qp)]
    apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    apply le_trans hr
    rw [mul_pow,← pow_mul, show (15001:ℕ) = 5001 + 10000 by decide,pow_add]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_left hi _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right qp (by decide)
  exact hc.trans ((Nat.mul_le_mul hq h).trans (by rw [← pow_succ']))

def traces (S : Finset Point) := S.powerset.filter fun X =>
  Support S X ∧ Long S X.card ∧ X.card ≤ 203 * budget S

theorem pair_union (S : Finset Point) :
    Grid.mass S S (RichPair S) ≤ ∑ X ∈ traces S, X.card * X.card := by
  rw [Grid.rowCount]
  have row (x) (_ : x ∈ S) : (S.filter (RichPair S x)).card ≤
      ∑ X ∈ traces S, if x ∈ X then X.card else 0 := by
    let U := fun X : Finset Point => if x ∈ X then X else ∅
    have sub : S.filter (RichPair S x) ⊆ (traces S).biUnion U := by
      intro y hy
      obtain ⟨_,X,h,h1,h2,hx,hy⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨mem_powerset.mpr h.sub,h,h1,h2⟩,
        by simpa only [U,ite_eq_left hx] using hy⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    refine sum_le_sum fun X _ => ?_
    unfold U
    split <;> simp
  apply (sum_le_sum row).trans
  rw [sum_comm]
  apply sum_le_sum
  intro X h
  have hs := (mem_filter.mp h).2.1.sub
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,smul_eq_mul]

theorem incidence_of_blocks (goal : BlockGoal) : IncidenceGoal := by
  obtain ⟨q₀,hg⟩ := goal
  let t := max (max q₀ 2000000) (2^1000)
  refine ⟨t^1000,?_⟩
  intro S _ hn hd _ _
  obtain ⟨q,hq,lo,hi⟩ := scale_window hn (le_max_right _ _)
  have hq' := (le_max_left _ _).trans hq
  have ha : 2000000 ≤ q := (le_max_right _ _).trans hq'
  have h (X) (hx : X ∈ traces S) : Support S X ∧ q^499 ≤ X.card ∧ X.card ≤ q^503 := by
    obtain ⟨_,hs,hl,hc⟩ := mem_filter.mp hx
    exact ⟨hs,bounds (by omega) lo hi hd hl hc⟩
  have hf : (traces S).card ≤ q^990 := by
    by_contra! e
    obtain ⟨F,hs,hf⟩ := exists_subset_card_eq e.le
    have hh := fun X hx => h X (hs hx)
    exact block_absurd (by omega) hf hh (hg q ((le_max_left _ _).trans hq') S F hi hf hh)
  have hu : ∑ X ∈ traces S, X.card * X.card ≤ (traces S).card * (q^503 * q^503) :=
    sum_le_card_nsmul _ _ _ (fun X hx => Nat.mul_self_le_mul_self (h X hx).2.2)
  apply (Nat.mul_le_mul ha ((pair_union S).trans (hu.trans (Nat.mul_le_mul_right _ hf)))).trans
  apply le_trans _ (Nat.pow_le_pow_left lo 2)
  rw [← pow_add,← pow_add,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

#print axioms Support.nine
#print axioms blocks_count
#print axioms incidence_of_blocks
end Orchard.RealRows.TheoremC
