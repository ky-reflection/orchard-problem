import research.translation.TheoremCTail
import research.translation.AxisSync
import research.translation.VectorGap

/-! Reduction to the union of pairs on rich traces. No sum over pivots
is charged to an incidence theorem. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
variable {S : Finset Point} {x y z : Point}

def Long (S : Finset Point) (d : ℕ) : Prop := S.card^2499 ≤ d^5000

def Support (S X : Finset Point) :=
  (∃ C : Curve, X = zeroSet S C.F) ∨ (∃ Q : Quad, Q.LineFree ∧ X = Q.trace S)

def RichPair (S : Finset Point) (x y : Point) :=
  ∃ X, Support S X ∧ Long S X.card ∧ X.card ≤ 203 * budget S ∧ x ∈ X ∧ y ∈ X

def ShortSupports (S : Finset Point) :=
  ∀ X, Support S X → X.card ≤ 203 * budget S

def SmallConics (S : Finset Point) :=
  ∀ Q : Quad, Q.LineFree → 4 * (Q.trace S).card ≤ S.card

theorem small {c : ArrangementRuns S} (hc : Input S c) (hn : 0 < S.card)
    (h : ¬ Large S) (hq : SmallConics S) : ShortSupports S := by
  have hd : defects S ≤ budget S * S.card := (ceiling hn (le_max_left _ _)).mp le_rfl
  have hd' : (defects S : ℤ) ≤ (budget S:ℤ)*S.card := by exact_mod_cast hd
  intro X hX
  by_contra! bad
  have he := Nat.mul_lt_mul_of_pos_left bad hn
  have he' : (S.card:ℤ)*(203*budget S) < (S.card:ℤ)*X.card := by exact_mod_cast he
  have pos := mul_nonneg (Int.natCast_nonneg (budget S)) (Int.natCast_nonneg S.card)
  rcases hX with ⟨C,rfl⟩|⟨Q,hl,rfl⟩
  · have hC : 2 * (zeroSet S C.F).card < S.card := lt_of_not_ge (fun a => h ⟨C,a⟩)
    have hC' : (S.card:ℤ) ≤ 2 * (offSet S C.F).card := by
      have := zero_add_off S C.F
      omega
    have hm := mul_le_mul_of_nonneg_right hC' (Int.natCast_nonneg (zeroSet S C.F).card)
    nlinarith only [hm,he',hd',hc.charge,c.system.exterior_product C.full C.noLine,pos]
  · have hq' : (S.card:ℤ) ≤ 2 * ((S.card:ℤ)-2*(Q.trace S).card+1) := by
      have := hq Q hl
      omega
    have hm := mul_le_mul_of_nonneg_right hq' (Int.natCast_nonneg (Q.trace S).card)
    nlinarith only [hm,he',hd',hc.charge,Quantization.conic_product c.system c.paths hl,pos]

structure Interior (S : Finset Point) (x y z : Point) where
  d : Run
  i : ℕ
  valid : d.Valid S x
  traced : d.Traced S x
  long : Long S d.m
  prev : 0 < i
  next : i+1 < d.m
  left : d.q i = y
  right : d.r i = z

def Seen (S : Finset Point) (x y : Point) := ∃ z, Nonempty (Interior S x y z)

theorem Interior.reg (w : Interior S x y z) : Regular S x y z := by
  have e := w.valid.central w.i (Nat.lt_of_succ_lt w.next)
  rwa [w.left,w.right] at e

theorem Interior.reduce (w : Interior S x y z) (hs : ShortSupports S)
    (a : ¬ RichPair S x y) (b : ¬ RichPair S x z) (c : ¬ RichPair S y z) :
    TwoLines w.d.partners := by
  have hy : y ∈ w.d.partners := by
    have ht := Run.q_mem (d := w.d) (Nat.lt_of_succ_lt w.next)
    rwa [w.left] at ht
  have hz : z ∈ w.d.partners := by
    have ht := Run.r_mem (d := w.d) (Nat.lt_of_succ_lt w.next)
    rwa [w.right] at ht
  have pay (X : Finset Point) (h : Support S X) (hc : w.d.m ≤ X.card)
      (p q : Point) (hp : p ∈ X) (hq : q ∈ X) : RichPair S p q :=
    ⟨X,h,w.long.trans (Nat.pow_le_pow_left hc _),hs X h,hp,hq⟩
  rcases w.valid.path.classify with ⟨F,hF,hl⟩|ht|⟨Q,hl,_,_,ht⟩|⟨Q,hl,hx,l,hil,hr,ht,_⟩
  · have he := hF.card_lt w.reg.p_mem w.valid.path.subset
    rw [w.valid.card] at he
    exact (a (pay _ (Or.inl ⟨⟨F,hF.1,hl⟩,rfl⟩) (by change w.d.m ≤ (zeroSet S F).card; omega)
      _ _ (mem_zeroSet.mpr ⟨w.reg.p_mem,hF.2.1⟩)
      (mem_zeroSet.mpr ⟨w.reg.q_mem,hF.2.2 _ hy⟩))).elim
  · exact ht
  · have he := card_le_card ht
    rw [w.valid.card] at he
    exact (c (pay (Q.trace S) (Or.inr ⟨Q,hl,rfl⟩) (by omega) _ _ (ht hy) (ht hz))).elim
  · have hh : (w.d.partners \ Q.trace S).card ≤ (Q.trace S).card := by
      apply mate_bound (S := S) x
      intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      obtain ⟨q,hq,r⟩ := w.valid.pairs p hp
      have pl := (ht _ hp).resolve_right (fun onQ => hn (Quad.mem_trace.mpr ⟨r.q_mem,onQ⟩))
      have ql := r.swap.swap_last.avoids hil (by omega) pl
      exact ⟨q,Quad.mem_trace.mpr ⟨r.r_mem,(ht _ hq).resolve_left ql⟩,r⟩
    have hi := card_sdiff_add_card_inter w.d.partners (Q.trace S)
    rw [w.valid.card] at hi
    have hj := card_le_card (inter_subset_right (s₁ := w.d.partners) (s₂ := Q.trace S))
    have hb := pay (Q.trace S) (Or.inr ⟨Q,hl,rfl⟩) (by omega) x
    have hxx : x ∈ Q.trace S := Quad.mem_trace.mpr ⟨w.reg.p_mem,hx⟩
    by_cases hyl : y ∈ l
    · have hzl := w.reg.swap.swap_last.avoids hil (by omega) hyl
      exact (b (hb z hxx (Quad.mem_trace.mpr ⟨w.reg.r_mem,(ht _ hz).resolve_left hzl⟩))).elim
    exact (a (hb y hxx (Quad.mem_trace.mpr ⟨w.reg.q_mem,(ht _ hy).resolve_left hyl⟩))).elim

def Bad (S : Finset Point) (x y : Point) := x ≠ y ∧ (¬ Seen S x y ∨ RichPair S x y)
def Unsafe (S : Finset Point) (x y : Point) := Bad S x y ∨ Bad S y x
def Clean (S : Finset Point) (x y z : Point) :=
  Regular S x y z ∧ ¬ Unsafe S x y ∧ ¬ Unsafe S x z ∧ ¬ Unsafe S y z

theorem clean_linear (S : Finset Point) : linearTriple S (Clean S) := by
  intro x y z h
  obtain ⟨hr,a,b,c⟩ := h
  exact ⟨hr,⟨hr.swap,fun e => a e.symm,c,b⟩,hr.swap_last,b,a,fun e => c e.symm⟩

theorem view (hs : ShortSupports S) (h : Clean S x y z) :
    ∃ w : Sync.View S x y z, Long S w.d.m := by
  obtain ⟨hr,a,b,c⟩ := h
  have hx : Seen S x y := by
    by_contra e
    exact a (.inl ⟨hr.pq,.inl e⟩)
  obtain ⟨t,⟨w⟩⟩ := hx
  obtain rfl := w.reg.unique hr
  have hc := w.reduce hs (fun e => a (.inl ⟨hr.pq,.inr e⟩))
    (fun e => b (.inl ⟨hr.pr,.inr e⟩)) (fun e => c (.inl ⟨hr.qr,.inr e⟩))
  exact ⟨⟨w.d,w.i,w.valid,w.traced,hc,w.prev,w.next,w.left,w.right⟩,w.long⟩

private def via (S : Finset Point) (x y : Point) :=
  ∃ z, Regular S x y z ∧ Unsafe S x z

private theorem via_le (S : Finset Point) : Grid.mass S S (via S) ≤ Grid.mass S S (Unsafe S) := by
  rw [Grid.rowCount,Grid.rowCount]
  apply sum_le_sum
  intro x _
  apply mate_bound (S := S) x
  intro y h
  obtain ⟨_,z,r,e⟩ := mem_filter.mp h
  exact ⟨z,mem_filter.mpr ⟨r.r_mem,e⟩,r⟩

theorem mass_or (S : Finset Point) (E F : Point → Point → Prop) :
    Grid.mass S S (fun x y => E x y ∨ F x y) ≤ Grid.mass S S E + Grid.mass S S F := by
  rw [Grid.rowCount,Grid.rowCount,Grid.rowCount,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  exact (card_le_card (show _ ⊆ S.filter (E x) ∪ S.filter (F x) from by
    intro y hy
    simp only [mem_filter] at hy
    obtain ⟨hy,h⟩ := hy
    exact mem_union.mpr (h.imp (fun e => mem_filter.mpr ⟨hy,e⟩) (fun e => mem_filter.mpr ⟨hy,e⟩))
  )).trans (card_union_le _ _)

theorem clean_loss (S : Finset Point) :
    uncovered S (Clean S) ≤ 6 * Grid.mass S S (Bad S) := by
  let E := fun x y => Unsafe S x y ∨ via S x y ∨ via S y x
  have hu : uncovered S (Clean S) ≤ Grid.mass S S E := by
    rw [Grid.rowCount]
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨hy,hn,h⟩ := mem_filter.mp hy
    simp only [mem_filter]
    refine ⟨hy,?_⟩
    by_contra he
    have a : ¬ Unsafe S x y := fun e => he (.inl e)
    have hs : Seen S x y := by
      by_contra e
      exact a (.inl ⟨hn,.inl e⟩)
    obtain ⟨z,⟨w⟩⟩ := hs
    exact h ⟨z,w.reg.r_mem,w.reg,a,fun e => he (.inr (.inl ⟨z,w.reg,e⟩)),
      fun e => he (.inr (.inr ⟨z,w.reg.swap,e⟩))⟩
  have ha : Grid.mass S S (Unsafe S) ≤ 2 * Grid.mass S S (Bad S) := by
    rw [two_mul]
    conv => rhs; rhs; rw [Grid.transpose]
    exact mass_or _ _ _
  have hb := mass_or S (via S) (fun x y => via S y x)
  rw [← Grid.transpose S S (via S)] at hb
  have hc : Grid.mass S S E ≤ Grid.mass S S (Unsafe S) +
      Grid.mass S S (fun x y => via S x y ∨ via S y x) := mass_or _ _ _
  have := via_le S
  omega

def Miss (S : Finset Point) (x y : Point) := x ≠ y ∧ ¬Seen S x y

theorem split_loss (S : Finset Point) :
    uncovered S (Clean S) ≤ 6 * (Grid.mass S S (Miss S) + Grid.mass S S (RichPair S)) := by
  apply (clean_loss S).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (mass_or S (Miss S) (RichPair S))
  rw [Grid.rowCount,Grid.rowCount]
  refine sum_le_sum fun x _ => card_le_card ?_
  intro y hy
  simp only [mem_filter] at hy ⊢
  obtain ⟨hy,hne,h⟩ := hy
  exact ⟨hy,h.imp_left (fun a => ⟨hne,a⟩)⟩

theorem cutoff {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k^5000 ≤ n^2499 ∧ ∀ j : ℕ, j^5000 < n^2499 → j ≤ k := by
  let A := (range (n+1)).filter fun j => j^5000 ≤ n^2499
  have ha : 1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),by
    rw [one_pow]; exact Nat.one_le_pow _ _ (by omega)⟩
  have ne : A.Nonempty := ⟨1,ha⟩
  refine ⟨A.max' ne,le_max' A _ ha,(mem_filter.mp (max'_mem A ne)).2,?_⟩
  intro j hj
  have he : j ≤ n := (Nat.pow_le_pow_iff_left (by decide : 5000 ≠ 0)).mp
    (hj.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact le_max' A _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hj.le⟩)

theorem short_cost {k : ℕ} (hk : 1 ≤ k)
    (hmax : ∀ j : ℕ, j^5000 < S.card^2499 → j ≤ k)
    {c : ArrangementRuns S} (hc : Input S c) :
    Grid.mass S S (Miss S) ≤ k * (90 * defects S) := by
  have row (p : Point) (hp : p ∈ S) :
      ((S.filter (Miss S p)).card : ℤ) ≤ k * (c.system.pivot p).charge := by
    let A := S.filter (Miss S p)
    have sub : A ⊆ S.erase p := by
      intro x hx
      obtain ⟨h,e,_⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨Ne.symm e,h⟩
    have ht := OrchardLosses.total_le (c.system.strips p)
      (f := fun T => ((A ∩ T).card : ℤ)) (g := fun _ => (4:ℤ)*k) (by
        intro T hT
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hT
        have hv := c.valid p hp d hd
        by_cases hl : Long S d.m
        · let B : Finset Point := {d.q 0,d.r 0,d.q (d.m-1),d.r (d.m-1)}
          have hb : A ∩ d.partners ⊆ B := by
            intro y hy
            obtain ⟨ha,ht⟩ := mem_inter.mp hy
            have bad := (mem_filter.mp ha).2.2
            have tr := (hc.witnessed p hp d hd).2
            rcases Run.partners_cases ht with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
            · by_cases a : i = 0 ∨ i = d.m-1
              · rcases a with rfl|rfl <;> simp [B]
              exact (bad ⟨d.r i,⟨⟨d,i,hv,tr,hl,by omega,by omega,rfl,rfl⟩⟩⟩).elim
            · by_cases a : i = 0 ∨ i = d.m-1
              · rcases a with rfl|rfl <;> simp [B]
              exact (bad ⟨d.q i,⟨⟨d.flip,i,hv.flip,tr.flip,hl,by omega,
                show i+1 < d.m by omega,rfl,rfl⟩⟩⟩).elim
          have e : B.card ≤ 4 := by
            unfold B
            apply (card_insert_le _ _).trans
            apply Nat.succ_le_succ
            apply (card_insert_le _ _).trans
            apply Nat.succ_le_succ
            exact (card_insert_le _ _).trans (by simp)
          have := card_le_card hb
          omega
        have a := card_le_card (inter_subset_right (s₁ := A) (s₂ := d.partners))
        rw [hv.card] at a
        have := hmax d.m (lt_of_not_ge hl)
        omega)
    rw [OrchardLosses.total_const] at ht
    have hb := c.system.charge_subset sub
    change (A.card : ℤ) ≤ _
    rw [OrchardTail.Pivot.charge,System.count]
    have hh := (c.system.pivot p).holes_nn
    have ha := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) hh
    nlinarith only [ha,hb,ht,mul_nonneg (Int.natCast_nonneg k)
      (Int.natCast_nonneg (c.system.strips p).length)]
  have hs := sum_le_sum row
  rw [← mul_sum,← System.total_charge] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_left hc.charge (Int.natCast_nonneg k))
  rw [Grid.rowCount]
  exact_mod_cast hh

theorem scale {n k d M : ℕ} (hn : M^10000 ≤ n) (hk : k^5000 ≤ n^2499)
    (hd : d^10000 ≤ n^15001) : M * k * d ≤ n^2 := by
  apply (Nat.pow_le_pow_iff_left (show 10000 ≠ 0 by decide)).mp
  rw [mul_pow,mul_pow,show k^10000 = (k^5000)^2 by rw [← pow_mul]]
  apply (Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.pow_le_pow_left hk 2)) hd).trans
  rw [← pow_mul,← pow_succ',← pow_add,← pow_mul]

#print axioms short_cost
#print axioms Interior.reduce
#print axioms clean_loss
end Orchard.RealRows.TheoremC
