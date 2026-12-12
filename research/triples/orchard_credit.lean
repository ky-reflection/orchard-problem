import triples.orchard_credit_data
import triples.orchard_reduction

/- Two complementary cut systems. At the first reference the improvement
   (3 or 6)*(ref-4) is booked against the reserve. Every reserve payment
   for a removed curve still uses the original nonnegative amount. -/
namespace OrchardCredit
open OrchardRange (Profile)
open OrchardChains (Piece Box band joined key coverX index_mem active coverX_sound
  limit second ints reserveOK)
open OrchardMesh (profiles rowOK J8 Z Cut spare den delta startAt)
set_option maxHeartbeats 320000000
set_option maxRecDepth 64000

def refN (n : Int) : Int := if n ≤ 263 then 262 else 265
def off (n : Int) : Int := if n ≤ 263 then 6 else 3
def gain (n : Int) := off n * (n-4)
def H18 (n : Int) := OrchardMesh.H18 n + off n*(n-4-delta n)
def loss (n a : Int) := 12*Z n a-7*H18 n

def adjust (ref : Int) (r : Piece) : Piece := {r with reserve := r.reserve-gain ref}
def net (q : Box) : Box := {q with parts := q.parts.map (adjust q.ref)}

def mixOK (n : Int) (z : Profile) (r : Piece) : Bool :=
  decide (0 < loss n z.a) && z.hull.all (fun h =>
    decide ((100*h.2-r.price*h.1)*loss n z.a ≤ 100*r.reserve*(5*h.2+174*h.1)))

def sizeOK (q : Box) (a : Int) : Bool :=
  let N := ints (q.ref-1) q.last
  let C := limit q a
  N.all (fun n => decide (min a (min (q.hiX+9) (second n a)) ≤ q.top)) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => q.parts.all (fun r =>
        reserveOK z C r || (decide (q.hiX ≤ 42 ∧ r.tax = 0) && N.all (fun n => mixOK n z r)))

def payable (q : Box) : Bool :=
  decide ((q.ref = 262 ∨ q.ref = 265) ∧ q.last = q.ref+1 ∧ 33 ≤ q.loX ∧ q.loX ≤ q.hiX ∧ q.hiX ≤ 160 ∧
    42 ≤ q.top ∧ q.top ≤ 160) &&
  q.parts.all (fun r => decide (1800 ≤ r.price ∧ r.price ≤ 2700 ∧
    0 ≤ r.reserve ∧ 0 ≤ r.tax)) &&
  (if q.firstA = 0 then
     decide (q.lastA = 0 ∧ q.top = 89) &&
       q.parts.all (fun r => decide (r.reserve = 0 ∧ r.tax = 0))
   else
     decide (90 ≤ q.firstA ∧ q.firstA ≤ q.lastA ∧ q.lastA ≤ 160 ∧
       9*q.last < q.firstA*q.firstA) && (ints q.firstA q.lastA).all (sizeOK q))

theorem first_shift (n p : Int) (hl : 261 ≤ n) (hu : n ≤ 266) (hp : 1800 ≤ p) :
    let N := max n (refN n)
    200*(N*N-45*N+266+gain (refN n))-p*(19*N-142) ≤
      200*(n*n-45*n+266)-p*(19*n-142)+(8800+19*p)*delta n +
      200*off n*(n-4-delta n) := by
  rcases show n = 261 ∨ n = 262 ∨ n = 263 ∨ n = 264 ∨ n = 265 ∨ n = 266 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl <;> simp [delta, gain, refN, off, Int.max_def] <;> omega

theorem payments_checked : boxes.all payable = true := by decide +kernel
theorem rows_checked : boxes.all (fun q => (net q).parts.all (rowOK (net q))) = true := by
  decide +kernel
theorem joins_checked : boxes.all (fun q => joined (net q) (net q).parts 0) = true := by
  decide +kernel
theorem places_checked : (0 :: ints 90 160).all (fun a =>
    coverX a 262 263 boxes (startAt a) && coverX a 265 266 boxes (startAt a)) = true := by decide +kernel

theorem place (n A x : Int) (ha : A ≤ 160) (hx : 33 ≤ x) (hy : x ≤ 160)
    (hs : ¬ (154 ≤ A ∧ x ≤ 42)) :
    ∃ q ∈ boxes, active q (key A) (refN n) (refN n+1) = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref = refN n ∧ q.last = refN n+1 ∧ payable q = true := by
  have hh' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp places_checked _ (index_mem A ha))
  have scan : coverX (key A) (refN n) (refN n+1) boxes (startAt (key A)) = true := by
    unfold refN
    split
    · exact hh'.1
    · exact hh'.2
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

def directOK (n a : Int) : Bool :=
  decide (20*max 0 (spare n a) < (21*H18 n - 16*Z n a)*den a) &&
  match profiles.find? (fun z => z.a == a) with
  | none => false
  | some z => z.hull.all (fun y => decide (5*y.2 ≤ 442*y.1))

theorem direct_checked : (ints 261 266).all (fun n =>
    (ints 154 160).all (directOK n)) = true := by decide +kernel

def Direct (n a : Int) : Prop :=
  ∃ g g' J J' : Int, Cut n a g J ∧ Cut n a g' J' ∧
    2*H18 n ≤ g+g' ∧ J+J' ≤ 2*J8 n

theorem direct_exclusion (n a : Int) (hn : 261 ≤ n) (hu : n ≤ 266)
    (hl : 154 ≤ a) (ha : a ≤ 160) : ¬ Direct n a := by
  have m1 : n ∈ ints 261 266 := OrchardNear.belongs hn hu
  have m2 : a ∈ ints 154 160 := OrchardNear.belongs hl ha
  have hd := List.all_eq_true.mp (List.all_eq_true.mp direct_checked _ m1) _ m2
  rintro ⟨g,g',J,J',hc,hc',hg,hJ⟩
  have h₁ := OrchardMesh.one_cut n a g J hl hc
  have h₂ := OrchardMesh.one_cut n a g' J' hl hc'
  have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).1
  have h₃ := Int.mul_nonneg (show 0 ≤ 180*(9*a+51) by omega)
    (show 0 ≤ 2*J8 n-(J+J') by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ g+g'-2*H18 n by omega)
    (show 0 ≤ den a by unfold den; omega)
  have he : 180*(9*a+51)*(2*J8 n-(J+J')) =
      -(180*(9*a+51)*(J-J8 n) + 180*(9*a+51)*(J'-J8 n)) := by grind
  have he' : (21*g-16*Z n a)*den a+(21*g'-16*Z n a)*den a =
      2*((21*H18 n-16*Z n a)*den a)+21*((g+g'-2*H18 n)*den a) := by grind
  omega

end OrchardCredit
#print axioms OrchardCredit.first_shift
#print axioms OrchardCredit.payments_checked
#print axioms OrchardCredit.rows_checked
#print axioms OrchardCredit.inconsistent
#print axioms OrchardCredit.direct_exclusion
