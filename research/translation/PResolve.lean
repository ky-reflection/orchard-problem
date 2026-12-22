import research.translation.PCharge
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {M : Finset Homogeneous} {G : Homogeneous → Rechart} {t L : ℕ}

theorem resolve (m : joints S M) (g : ∀ O ∈ M, Pole S O (G O))
    (long : ∀ d, Long S d → t+3 ≤ d)
    (h : Coordinated S x y z) (e : ¬ edge (charge S t L M G) x y)
    (f : ¬ edge (charge S t L M G) x z) (k : ¬ edge (charge S t L M G) y z) :
    ∃ O ∈ heavy S t L M, Live S t (G O) x y z ∧
      x ∈ core S t G (heavy S t L M) O ∧ y ∈ core S t G (heavy S t L M) O ∧
      z ∈ core S t G (heavy S t L M) O := by
  obtain ⟨w,v,u,lw,lv,lu,A,B,C,fr,aw,av,au,_⟩ := h
  have fb : Sync.Frame S y z x B C A :=
    ⟨fr.2.1,fr.2.2.1,fr.1,fr.2.2.2.2.1,fr.2.2.2.2.2,fr.2.2.2.1⟩
  have fc : Sync.Frame S z x y C A B :=
    ⟨fr.2.2.1,fr.1,fr.2.1,fr.2.2.2.2.2,fr.2.2.2.1,fr.2.2.2.2.1⟩
  obtain ⟨O,mo,oa,ob⟩ := m.2 A (axis_in fr.1) B (axis_in fr.2.1) fr.2.2.2.1
  obtain ⟨P,mp,pb,pc⟩ := m.2 B (axis_in fb.1) C (axis_in fb.2.1) fb.2.2.2.1
  have no := m.1 O mo
  have np := m.1 P mp
  have rx := (walk fc au).reaches (Nat.lt_of_succ_lt u.next) (long _ lu) no oa (.inl ob)
  have ry := (walk fr aw).reaches (Nat.lt_of_succ_lt w.next) (long _ lw) no ob (.inr oa)
  have sy := (walk fr aw).reaches (Nat.lt_of_succ_lt w.next) (long _ lw) np pb (.inl pc)
  have sz := (walk fb av).reaches (Nat.lt_of_succ_lt v.next) (long _ lv) np pc (.inr pb)
  rw [u.left] at rx
  rw [w.left] at ry sy
  rw [v.left] at sz
  have ho : O ∈ heavy S t L M := mem_filter.mpr ⟨mo,le_of_not_gt fun lt =>
    e (.inl (.inl ⟨O,mo,lt,rx,ry⟩))⟩
  have hp : P ∈ heavy S t L M := mem_filter.mpr ⟨mp,le_of_not_gt fun lt =>
    k (.inl (.inl ⟨P,mp,lt,sy,sz⟩))⟩
  have ny : y ∉ excluded S t G (heavy S t L M) := fun a => k (.inl (.inr a))
  have eq : O = P := by
    by_contra n
    refine ny (cut_mem ho hp n (.inl (mem_filter.mpr ⟨w.central.q_mem,?_⟩)))
    exact third (ProjectiveCubic.independent_of_ne no np n) (rv fr.2.1.line)
      ob pb ((rm fr.2.1.line).mpr fr.2.1.center)
  subst P
  have hx := live fr aw (long _ lw) no (g O mo) oa ob pc
  have hy := live fb av (long _ lv) no (g O mo) ob pc oa
  have hz := live fc au (long _ lu) no (g O mo) pc oa ob
  exact ⟨O,ho,hx,mem_sdiff.mpr ⟨hz.mem,fun a => e (.inl (.inr a))⟩,
    mem_sdiff.mpr ⟨hx.mem,ny⟩,mem_sdiff.mpr ⟨hy.mem,fun a => f (.inr (.inr a))⟩⟩

theorem finish {T : Triples} (m : joints S M) (g : ∀ O ∈ M, Pole S O (G O))
    (long : ∀ d, Long S d → t+3 ≤ d) (hn : 3 ≤ S.card)
    (budget : 2400000 * Grid.mass S S (charge S t L M G) ≤ S.card^2)
    (h : linearTriple S T) (loss : 200000 * uncovered S T ≤ S.card^2)
    (co : ∀ x y z, T x y z → Coordinated S x y z) : PencilConclusion S T := by
  let E := charge S t L M G
  let H := heavy S t L M
  let F := core S t G H
  have good (x y z) (w : keep T E x y z) :
      ∃ O ∈ H, Live S t (G O) x y z ∧ x ∈ F O ∧ y ∈ F O ∧ z ∈ F O :=
    resolve m g long (co _ _ _ w.1) w.2.1 w.2.2.1 w.2.2.2
  have l := keep_loss h E
  change 2400000 * Grid.mass S S E ≤ _ at budget
  have sep := disjoint_core S t G H
  obtain ⟨O,ho,U,lin,sub,b⟩ := concentrate H F (keep_linear (E := E) h) hn (by omega)
    sep (by
      intro x y z k
      obtain ⟨P,hp,_,e⟩ := good x y z k
      exact ⟨P,hp,e⟩)
  refine .inr ⟨U,lin,fun x y z k => (sub x y z k).1.1,by omega,?_⟩
  apply Live.vertical (g := G O) (t := t)
  intro x y z k
  obtain ⟨a,d⟩ := sub x y z k
  obtain ⟨P,hp,v,hx,_⟩ := good x y z a
  have eq := sep O ho P hp x d hx
  exact eq.symm ▸ v

end Orchard.RealRows.TheoremC.Pencil
