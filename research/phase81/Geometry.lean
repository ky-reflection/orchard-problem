import research.phase81.Finite
import research.phase8.Interior
import research.translation.Phase7Conics

/-! From an arbitrary non-collinear ten-anchor window to a large cubic.
The second use of the conic product bound reduces 360 to 181. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Phase81
open CommonStep TheoremC ProjectiveCubic

variable {S : Finset Point} {q : ℕ → Point} {p : Point} {Q : Quad}

def OnQuad (q : ℕ → Point) (Q : Quad) :=
  Q.LineFree ∧ ∀ i, i < 10 → Q.On (q i)

def OnCubic (q : ℕ → Point) :=
  ∃ C : Curve, ∀ i, i < 10 → ZeroAt C.F (q i)

theorem same_quad (hq : Set.InjOn q ↑(range 10)) {P : Quad}
    (hQ : OnQuad q Q) (hP : OnQuad q P) (x : Point) :
    P.On x ↔ Q.On x := by
  by_contra diff
  have h : ((range 10).image q).card ≤ 4 := by
    apply hQ.1.common_le_four hP.1 ⟨x,diff⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨hQ.2 i (mem_range.mp hi),hP.2 i (mem_range.mp hi)⟩
  rw [card_image_of_injOn hq,card_range] at h
  omega

theorem quad_of_centre (hq : Set.InjOn q ↑(range 10))
    (hnc : ¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l)
    (hno : ¬ OnCubic q) (hp : Centre S q p) :
    ∃ P, OnQuad q P ∧
      (p ∈ P.trace S ∨ ∃ y ∈ P.trace S, Regular S (q 0) p y) := by
  obtain ⟨u,v,w,a,b,c⟩ := hp
  obtain ⟨r,h⟩ := make_run hq a b c
  let d := Run.mk 10 q r v u
  change d.Valid S p at h
  have h₀ := h.central 0 (show 0 < d.m from Nat.zero_lt_succ _)
  rcases h.path.classify with ⟨F,hF,hl⟩ | ht | ⟨P,hP,_,_,hs⟩ |
      ⟨P,hP,hp,l,hl,hr,hs,hit⟩
  · exact (hno ⟨⟨F,hF.1,hl⟩,fun i hi => hF.2.2 _ (Run.q_mem (show i < d.m from hi))⟩).elim
  · obtain ⟨l,_,hl,_,_,_,hcol⟩ := Sync.split_axes h ht
    exact (hnc ⟨l,hl,fun i hi => (hcol i hi).1⟩).elim
  · refine ⟨P,⟨hP,?_⟩,Or.inr ⟨d.r 0,hs (Run.r_mem (show 0 < d.m from Nat.zero_lt_succ _)),h₀.swap⟩⟩
    intro i hi
    exact (Quad.mem_trace.mp (hs (Run.q_mem (show i < d.m from hi)))).2
  · have stable := Phase8.column_constant h hl (by omega : 4 ≤ (pointsOn S l).card)
      (fun i hi => hit _ (Run.q_mem hi) _ (Run.r_mem hi) (h.central i hi))
    have off : d.q 0 ∉ l := fun e => hnc ⟨l,hl,fun i hi => (stable i hi).mpr e⟩
    refine ⟨P,⟨hP,?_⟩,Or.inl (Quad.mem_trace.mpr ⟨h₀.p_mem,hp⟩)⟩
    intro i hi
    exact (hs _ (Run.q_mem (show i < d.m from hi))).resolve_left
      (fun e => off ((stable i hi).mp e))

theorem quad_capacity (hq : Set.InjOn q ↑(range 10))
    (hnc : ¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l)
    (hno : ¬ OnCubic q) (hQ : OnQuad q Q) :
    (centres S q).card ≤ 2 * (Q.trace S).card := by
  let A := S.filter fun p => ∃ y ∈ Q.trace S, Regular S (q 0) p y
  have small : A.card ≤ (Q.trace S).card :=
    mate_bound (S := S) (q 0) (fun _ h => (mem_filter.mp h).2)
  have sub : centres S q ⊆ Q.trace S ∪ A := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    obtain ⟨P,hP,h⟩ := quad_of_centre hq hnc hno hp
    have transfer : P.trace S ⊆ Q.trace S := by
      intro x hx
      obtain ⟨m,e⟩ := Quad.mem_trace.mp hx
      exact Quad.mem_trace.mpr ⟨m,(same_quad hq hQ hP x).mp e⟩
    rcases h with h|⟨y,hy,r⟩
    · exact mem_union_left _ (transfer h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,y,transfer hy,r⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem budget_margin (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card ^ 2) :
    100000 * budget S ≤ S.card := by
  by_cases h : budget S ≤ 1
  · omega
  have he : (budget S - 1) * S.card < defects S := by
    by_contra! g
    have := (ceiling (S := S) (by omega) (show 1 ≤ budget S - 1 by omega)).mpr g
    omega
  have hlt := (Nat.mul_lt_mul_of_pos_left he (show 0 < 1000000000 by decide)).trans_le hd
  rw [← Nat.mul_assoc,sq] at hlt
  have := Nat.lt_of_mul_lt_mul_right hlt
  omega

theorem conic_arithmetic {n b m D : ℕ}
    (hn : 0 < n) (hb : 100000 * b ≤ n) (hd : D ≤ b*n) (hq : 4*m ≤ n)
    (hp : (m : ℤ) * (n - 2*(m : ℤ) + 1) ≤ 90 * (D : ℤ)) :
    2*m ≤ 181*b := by
  have hD : (D : ℤ) ≤ (b : ℤ)*n := by exact_mod_cast hd
  have coarse : m ≤ 180*b := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right h hn
    have h₂ : (180*(b:ℤ))*n < (m:ℤ)*n := by exact_mod_cast h₁
    have h₃ := mul_le_mul_of_nonneg_left
      (show (n:ℤ) ≤ 2*((n:ℤ) - 2*m + 1) by omega) (Int.natCast_nonneg m)
    nlinarith only [h₂,h₃,hp,hD]
  by_contra! h
  have h₁ := Nat.mul_lt_mul_of_pos_right h hn
  have h₂ : (181*(b:ℤ))*n < (2*(m:ℤ))*n := by exact_mod_cast h₁
  have h₃ := mul_le_mul_of_nonneg_left
    (show 180*(n:ℤ) ≤ 181*((n:ℤ) - 2*m + 1) by omega) (Int.natCast_nonneg m)
  nlinarith only [h₂,h₃,hp,hD]

theorem conic_bound {c : ArrangementRuns S} (hc : Input S c)
    (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card ^ 2)
    (hQ : Q.LineFree) :
    2 * (Q.trace S).card ≤ 181 * budget S := by
  exact conic_arithmetic (by omega) (budget_margin hn hd)
    ((ceiling (by omega) (show 1 ≤ budget S from le_max_left _ _)).mp le_rfl)
    (phase7_small_conics hc hn hd Q hQ)
    ((Quantization.conic_product c.system c.paths hQ).trans hc.charge)

theorem cubic_of_window {c : ArrangementRuns S} (hc : Input S c)
    (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card ^ 2)
    (hq : Set.InjOn q ↑(range 10))
    (hnc : ¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l)
    (hbig : 181 * budget S < (centres S q).card) :
    CubicSeed S := by
  have hcub : OnCubic q := by
    by_contra hno
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (centres S q).card by omega)
    obtain ⟨Q,hQ,_⟩ := quad_of_centre (S := S) (p := p) hq hnc hno (mem_filter.mp hp).2
    exact hbig.not_ge ((quad_capacity hq hnc hno hQ).trans (conic_bound hc hn hd hQ.1))
  obtain ⟨C,hC⟩ := hcub
  have sub : centres S q ⊆ zeroSet S C.F := by
    intro p hp
    obtain ⟨u,v,w,a,b,c⟩ := (mem_filter.mp hp).2
    obtain ⟨m,e,_⟩ := mem_smoothSet.mp (on_curve hq C.full C.noLine hC a b c)
    exact mem_zeroSet.mpr ⟨m,e⟩
  exact ⟨C,(show 102 * budget S ≤ (centres S q).card by omega).trans (card_le_card sub)⟩

theorem large_of_cubic_seed {c : ArrangementRuns S} (hc : Input S c)
    (hn : 30000 * budget S ≤ S.card) (h : CubicSeed S) : Large S := by
  obtain ⟨C,hC⟩ := h
  have hb : 1 ≤ budget S := le_max_left _ _
  have hd := (ceiling (show 0 < S.card by omega) hb).mp le_rfl
  have hp : 8 * (zeroSet S C.F).card * (offSet S C.F).card ≤
      810 * budget S * S.card := by
    have hd' : (defects S : ℤ) ≤ (budget S : ℤ) * S.card := by exact_mod_cast hd
    have hp' : 8 * ((zeroSet S C.F).card : ℤ) * (offSet S C.F).card ≤
        810 * (budget S : ℤ) * S.card := by
      linarith only [hd',hc.charge,c.system.exterior_product C.full C.noLine]
    exact_mod_cast hp'
  have eq := zero_add_off S C.F
  have := small_exterior hb (hn.trans_eq eq.symm) hC (by rw [eq]; exact hp)
  exact ⟨C,by omega⟩

theorem window_large (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card ^ 2)
    (hq : Set.InjOn q ↑(range 10))
    (hnc : ¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l)
    (hbig : 181 * budget S < (centres S q).card) : Large S := by
  have h := budget_margin hn hd
  have hb : 1 ≤ budget S := le_max_left _ _
  have hm : 30000 * budget S ≤ S.card := by omega
  obtain ⟨c,hc⟩ := input hb ((ceiling (by omega) hb).mp le_rfl) hm
  exact large_of_cubic_seed hc hm (cubic_of_window hc hn hd hq hnc hbig)

theorem window_recover (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card ^ 2)
    (hq : Set.InjOn q ↑(range 10))
    (hnc : ¬ ∃ l, IsLine l ∧ ∀ i, i < 10 → q i ∈ l)
    (hbig : 181 * budget S < (centres S q).card) : Conclusion S := by
  have h := budget_margin hn hd
  have hb : 1 ≤ budget S := le_max_left _ _
  have hm : 30000 * budget S ≤ S.card := by omega
  obtain ⟨c,hc⟩ := input hb ((ceiling (by omega) hb).mp le_rfl) hm
  exact recover hc hm (window_large hn hd hq hnc hbig)

theorem energy_recover (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card ^ 2)
    (h : 24 * energy S < (S.card - 181 * budget S) * (seeds S).card) : Conclusion S := by
  obtain ⟨_,hq,_,hnc,hbig⟩ := window h
  exact window_recover hn hd hq hnc hbig

#print axioms same_quad
#print axioms quad_of_centre
#print axioms quad_capacity
#print axioms budget_margin
#print axioms conic_arithmetic
#print axioms conic_bound
#print axioms cubic_of_window
#print axioms large_of_cubic_seed
#print axioms window_large
#print axioms window_recover
#print axioms energy_recover

end Orchard.RealRows.Phase81
