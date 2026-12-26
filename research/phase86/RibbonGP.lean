import research.phase86.RibbonCover
import research.phase86.GPRoute

noncomputable section
namespace OrchardAudit86.GP
open Finset Orchard Orchard.RealRows.TheoremC Sweep
open scoped Classical
variable {A : Type} {C P T : Type*} {s : Lines A} {S : Finset C}
    {g : PoleTable C P T} {center : C → Point} {code : T → A × Point} {pole : P → Point}

def Seen (S : Finset C) (g : PoleTable C P T) (center : C → Point)
    (code : T → A × Point) (a : A) (p : Point) (u : T) : Prop :=
  ∃ x ∈ S, center x = p ∧ Uses g x u ∧ (code u).1 = a

def Nested (S : Finset C) (g : PoleTable C P T) (center : C → Point)
    (code : T → A × Point) : Prop :=
  ∀ a p q r t u v, Seen S g center code a p u → Seen S g center code a q v →
    Seen S g center code a r u → Seen S g center code a t v →
    p.1 < q.1 → q.1 < r.1 → r.1 < t.1 → v = u

namespace Physical
variable (h : Physical s S g center code pole)
include h

theorem unique_seen {U : Finset C} (hu : U ⊆ S)
    {a p u v} (hp : Seen U g center code a p u) (hq : Seen U g center code a p v) :
    u = v := by
  obtain ⟨x,hx,ex,ux,ax⟩ := hp
  obtain ⟨y,hy,ey,uy,ay⟩ := hq
  obtain rfl := h.center_inj (hu hx) (hu hy) (ex.trans ey.symm)
  exact h.unique_label x (hu hx) u v ux uy (ax.trans ay.symm)

theorem build [Nonempty T] (d : Nested S g center code) (U : Finset C) (hu : U ⊆ S)
    (V : Finset T) (hv : ∀ x ∈ U, ∀ u, Uses g x u → u ∈ V)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ (w : Ribbon s T) (time : C → ℕ), w.B = B ∧
      (∑ a ∈ s.labels, (w.r.allowed a).card) ≤ V.card ∧
      ∀ x ∈ U, ∀ u, Uses g x u → time x < w.N ∧
        w.r.alive (code u).1 (time x) ∧ w.r.atTime (code u).1 (time x) = u := by
  let E := U.image center
  obtain ⟨v,inj,_,onto,mono⟩ := samples E
  let allow := fun a => V.filter fun u => (code u).1 = a
  let alive := fun a i => i < E.card ∧ ∃ u, Seen U g center code a (v i) u
  have exists_t (a i) : ∃ u, alive a i → Seen U g center code a (v i) u := by
    by_cases q : alive a i
    · exact ⟨q.2.choose,fun _ => q.2.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun p => (q p).elim⟩
  choose t ht using exists_t
  have at_s (a i) (e : alive a i) : Seen S g center code a (v i) (t a i) := by
    obtain ⟨x,hx,m,b,c⟩ := ht a i e
    exact ⟨x,hu hx,m,b,c⟩
  have info (a i) (e : alive a i) :
      s.y (v i).1 a = (v i).2 ∧ (s.hits (v i).1 (v i).2).card ≤ 3 := by
    obtain ⟨x,hx,m,b,c⟩ := at_s a i e
    rw [← m,← c]
    exact ⟨(mem_filter.mp (h.on_center x hx _ b)).2,(h.hits x hx).le⟩
  have strict (a i j) (ei : alive a i) (ej : alive a j) (le : i < j) :
      (v i).1 < (v j).1 := by
    apply (mono le.le).lt_of_ne
    intro e
    dsimp only at e
    have m := (info a i ei).1
    rw [e] at m
    exact le.ne (inj (mem_range.mpr ei.1) (mem_range.mpr ej.1)
      (Prod.ext e (m.symm.trans (info a j ej).1)))
  have nested : ∀ a i j k l, i < j → j < k → k < l →
      alive a i → alive a j → alive a k → alive a l →
      t a i = t a k → t a j = t a l → t a j = t a k := by
    intro a i j k l e f g' hi hj hk hl b c
    have a₀ := at_s a i hi
    rw [b] at a₀
    have a₃ := at_s a l hl
    rw [← c] at a₃
    exact d a _ _ _ _ _ _ a₀ (at_s a j hj) (at_s a k hk) a₃
      (strict a i j hi hj e) (strict a j k hj hk f) (strict a k l hk hl g')
  have ok : ∀ a i, alive a i → t a i ∈ allow a := by
    intro a i e
    obtain ⟨x,hx,_,b,c⟩ := ht a i e
    exact mem_filter.mpr ⟨hv x hx _ b,c⟩
  let w : Ribbon s T := ⟨⟨allow,alive,t,ok,nested⟩, E.card, fun i => (v i).1,
    fun i => (v i).2,mono,info,B,hB⟩
  have ex (x : C) : ∃ i, x ∈ U → i < E.card ∧ v i = center x := by
    by_cases m : x ∈ U
    · obtain ⟨i,b,c⟩ := onto _ (mem_image_of_mem center m)
      exact ⟨i,fun _ => ⟨b,c⟩⟩
    exact ⟨0,fun p => (m p).elim⟩
  choose time he using ex
  refine ⟨w,time,rfl,?_,?_⟩
  · change (∑ a ∈ s.labels, (allow a).card) ≤ V.card
    unfold allow
    simp only [card_filter]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
    intro u _
    rw [← card_filter]
    exact card_le_one.mpr (fun _ m _ n => (mem_filter.mp m).2.symm.trans (mem_filter.mp n).2)
  intro x hx u m
  obtain ⟨l,b⟩ := he x hx
  have seen : Seen U g center code (code u).1 (v (time x)) u := ⟨x,hx,b.symm,m,rfl⟩
  have e : alive (code u).1 (time x) := ⟨l,u,seen⟩
  exact ⟨l,e,h.unique_seen hu (ht _ _ e) seen⟩

theorem routing [Nonempty T] [Nonempty A] (d : Nested S g center code) :
    Routing S g s.labels.card := by
  intro U hu V _ hv B hB
  obtain ⟨w,time,rfl,cost,ok⟩ := h.build d U hu V hv B hB
  obtain ⟨q,f,n,order,read⟩ := w.cover.timeline w.depth
  let e := fun x u => f (w.key (code u).1 (time x))
  have good (x) (hx : x ∈ U) (u) (p : Uses g x u) :
      e x u ∈ q.active (w.band (time x)) (time x) ∧
      q.ticket (e x u) = u ∧ q.band (e x u) = w.band (time x) := by
    obtain ⟨hi,a,t⟩ := ok x hx u p
    obtain ⟨mem,b,l,r⟩ := w.include_key (mem_filter.mp (h.on_center x (hu hx) u p)).1 hi a
    obtain ⟨k,et,eb,el,er⟩ := read _ mem
    refine ⟨mem_filter.mpr ⟨mem_range.mpr k,eb,el.le.trans l,r.trans er.ge⟩,et.trans (b.trans t),eb⟩
  have p (x) (hx : x ∈ U) := good x hx (g.a x).1 (Or.inl rfl)
  have r (x) (hx : x ∈ U) := good x hx (g.b x).1 (Or.inr (.inl rfl))
  have t (x) (hx : x ∈ U) := good x hx (g.c x).1 (Or.inr (.inr rfl))
  let E : Timeline.Events C := ⟨time, fun x => e x (g.a x).1, fun x => e x (g.b x).1,
    fun x => e x (g.c x).1⟩
  refine ⟨q,E,order,⟨?_,?_,?_,fun x hx => (p x hx).2.1,
    fun x hx => (r x hx).2.1,fun x hx => (t x hx).2.1⟩,?_⟩
  · intro x hx
    simp only [E,(p x hx).2.2]
    exact (p x hx).1
  · intro x hx
    simp only [E,(p x hx).2.2]
    exact (r x hx).1
  · intro x hx
    simp only [E,(p x hx).2.2]
    exact (t x hx).1
  rw [n]
  exact w.size.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ cost) le_rfl) le_rfl))

end Physical
#print axioms Physical.routing
#print axioms Physical.build
end OrchardAudit86.GP
