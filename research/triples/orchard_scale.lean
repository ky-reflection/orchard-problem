import triples.orchard_scale_cost
import triples.orchard_scale_data

/- Price-nine payments at 258, 259 and 260. Earlier proofs use the
   separate credit and mesh tables. Here the first unremoved block
   stops at 87. The transfer at the reference size is 6*(259-4). -/
namespace OrchardScale
open OrchardRange (Profile)
open OrchardChains (Piece Box band joined active coverX coverX_sound ints reserveOK residual)
open OrchardMesh (profiles rowOK delta)
open OrchardCredit (H18 loss mixOK net gain)
open OrchardNear (belongs)
set_option maxHeartbeats 320000000
set_option maxRecDepth 64000

def second (n a : Int) : Int := (J2 n / 2 - a*(n-a) - 162)/(a-9)
def limit (q : Box) (a : Int) : Int :=
  (ints 258 260).foldl (fun v n =>
    (ints q.loX q.hiX).foldl (fun w x =>
      max w ((J2 n-2*a*(n-a)-2*residual n a x)/9)) v) 0

def startAt (a : Int) := if 148 ≤ a then 41 else 33
def key (a : Int) : Int := if a ≤ 87 then 0 else a
theorem index_mem (a : Int) (ha : a ≤ 155) : key a ∈ 0 :: ints 88 155 := by
  unfold key
  split
  · exact List.mem_cons_self
  · exact List.mem_cons.mpr (Or.inr (belongs (by omega) ha))

def sizeOK (q : Box) (a : Int) : Bool :=
  let N := ints (q.ref-1) q.last
  let C := limit q a
  N.all (fun n => decide (min a (min (q.hiX+9) (second n a)) ≤ q.top)) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => q.parts.all (fun r =>
        reserveOK z C r || (decide (q.hiX ≤ 42 ∧ r.tax = 0) && N.all (fun n => mixOK n z r)))

def payable (q : Box) : Bool :=
  decide (q.ref = 259 ∧ q.last = 260 ∧ 33 ≤ q.loX ∧ q.loX ≤ q.hiX ∧ q.hiX ≤ 160 ∧
    42 ≤ q.top ∧ q.top ≤ 160) &&
  q.parts.all (fun r => decide (1800 ≤ r.price ∧ r.price ≤ 2700 ∧
    0 ≤ r.reserve ∧ 0 ≤ r.tax)) &&
  (if q.firstA = 0 then
     decide (q.lastA = 0 ∧ q.top = 87) &&
       q.parts.all (fun r => decide (r.reserve = 0 ∧ r.tax = 0))
   else
     decide (88 ≤ q.firstA ∧ q.firstA ≤ q.lastA ∧ q.lastA ≤ 155 ∧
       9*q.last < q.firstA*q.firstA) && (ints q.firstA q.lastA).all (sizeOK q))

theorem first_shift (n p : Int) (hl : 258 ≤ n) (hu : n ≤ 260) (hp : 1800 ≤ p) :
    let N := max n 259
    200*(N*N-45*N+266+gain 259)-p*(19*N-142) ≤
      200*(n*n-45*n+266)-p*(19*n-142)+(8800+19*p)*delta n +
      1200*(n-4-delta n) := by
  rcases show n = 258 ∨ n = 259 ∨ n = 260 by omega with
      rfl|rfl|rfl <;> simp [delta, gain, OrchardCredit.off, Int.max_def] <;> omega

theorem payments_checked : boxes.all payable = true := by decide +kernel
theorem rows_checked : boxes.all (fun q => (net q).parts.all (rowOK (net q))) = true := by
  decide +kernel
theorem joins_checked : boxes.all (fun q => joined (net q) (net q).parts 0) = true := by
  decide +kernel
theorem places_checked : (0 :: ints 88 155).all (fun a =>
    coverX a 259 260 boxes (startAt a)) = true := by decide +kernel

theorem place (A x : Int) (ha : A ≤ 155) (hx : 33 ≤ x) (hy : x ≤ 160)
    (hs : ¬ (148 ≤ A ∧ x ≤ 40)) :
    ∃ q ∈ boxes, active q (key A) 259 260 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref = 259 ∧ q.last = 260 ∧ payable q = true := by
  have scan := List.all_eq_true.mp places_checked _ (index_mem A ha)
  have he : startAt (key A) ≤ x := by
    unfold startAt key
    split <;> split <;> omega
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := coverX_sound _ _ _ _ hy boxes _ he scan
  have hh := h₁
  unfold active at hh
  have eq := of_decide_eq_true hh
  exact ⟨q,hq,h₁,h₂,h₃,by omega,by omega,List.all_eq_true.mp payments_checked q hq⟩

theorem inconsistent (q : Box) (n T c : Int) (hq : q ∈ boxes)
    (hn : q.ref ≤ n) (hi : n ≤ q.last) (hc : 0 < c) (ht : 0 ≤ T) :
    ¬ OrchardMesh.Accounts (net q) n T c := by
  intro h
  exact OrchardMesh.conflict (net q) n T c (List.all_eq_true.mp rows_checked q hq)
    hn hi hc h _ (fun _ hx => hx) 0 (List.all_eq_true.mp joins_checked q hq) (by omega)

end OrchardScale
#print axioms OrchardScale.first_shift
#print axioms OrchardScale.payments_checked
#print axioms OrchardScale.rows_checked
#print axioms OrchardScale.place
#print axioms OrchardScale.inconsistent
