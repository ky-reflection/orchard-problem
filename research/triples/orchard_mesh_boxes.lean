import triples.orchard_mesh_data
import triples.orchard_chain_boxes

namespace OrchardMesh
open OrchardRange
open OrchardChains (Box Piece ints second limit reserveOK coverX active key index_mem coverX_sound)
set_option maxHeartbeats 360000000
set_option maxRecDepth 65000

def delta (n : Int) : Int := if n%3 = 0 then 2 else 0
def J8 (n : Int) : Int := 87*(n-delta n)-630
def H18 (n : Int) : Int := n*n-216*n+1544+215*delta n
def Z (n a : Int) : Int := n*n-3*a*(n-a)-4-delta n
def loss (n a : Int) : Int := 12*Z n a-7*H18 n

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
  decide (33 ≤ q.loX ∧ q.loX ≤ q.hiX ∧ q.hiX ≤ 160 ∧ 42 ≤ q.top ∧ q.top ≤ 160) &&
  q.parts.all (fun r => decide (1800 ≤ r.price ∧ r.price ≤ 2700 ∧
    0 ≤ r.reserve ∧ 0 ≤ r.tax)) &&
  (if q.firstA = 0 then
     decide (q.lastA = 0 ∧ q.top = 89) &&
       q.parts.all (fun r => decide (r.reserve = 0 ∧ r.tax = 0))
   else
     decide (90 ≤ q.firstA ∧ q.firstA ≤ q.lastA ∧ q.lastA ≤ 160 ∧
       9*q.last < q.firstA*q.firstA) && (ints q.firstA q.lastA).all (sizeOK q))

theorem payments_checked : boxes.all payable = true := by decide +kernel

def startAt (a : Int) := if 154 ≤ a then 43 else 33

theorem places_checked : (0 :: ints 90 160).all (fun a =>
    coverX a 268 269 boxes (startAt a)) = true := by decide +kernel

theorem place (A x : Int) (ha : A ≤ 160) (hx : 33 ≤ x) (hy : x ≤ 160)
    (hs : ¬ (154 ≤ A ∧ x ≤ 42)) :
    ∃ q ∈ boxes, active q (key A) 268 269 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref = 268 ∧ q.last = 269 ∧ payable q = true := by
  have scan := List.all_eq_true.mp places_checked _ (index_mem A ha)
  have he : startAt (key A) ≤ x := by
    unfold startAt key
    split <;> split <;> omega
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := coverX_sound _ _ _ _ hy boxes _ he scan
  have hh := h₁
  unfold active at hh
  have eq := of_decide_eq_true hh
  exact ⟨q,hq,h₁,h₂,h₃,by omega,by omega,List.all_eq_true.mp payments_checked q hq⟩

/-- Numerator for the mean bound on L_O + nu/4. -/
def spare (n a : Int) : Int :=
  let k := n-a
  let w := 9*a+51
  (9*J8 n-8*a*k)*w - 1080*a*(a-1)-9*(w-120)*(k*(a-k+1))

def den (a : Int) : Int := 9*(9*a+51-120)

def directOK (n a : Int) : Bool :=
  decide (20*max 0 (spare n a) < (21*H18 n - 16*Z n a)*den a) &&
  match profiles.find? (fun z => z.a == a) with
  | none => false
  | some z => z.hull.all (fun y => decide (5*y.2 ≤ 442*y.1))

theorem direct_checked : (ints 267 269).all (fun n =>
    (ints 154 160).all (directOK n)) = true := by decide +kernel

theorem direct_info (n a : Int) (hn : 267 ≤ n) (hu : n ≤ 269)
    (hl : 154 ≤ a) (ha : a ≤ 160) : directOK n a = true := by
  have m1 : n ∈ ints 267 269 := by
    unfold ints
    exact List.mem_map.mpr ⟨(n-267).toNat,List.mem_range.mpr (by omega),by omega⟩
  have m2 : a ∈ ints 154 160 := by
    unfold ints
    exact List.mem_map.mpr ⟨(a-154).toNat,List.mem_range.mpr (by omega),by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp direct_checked _ m1) _ m2

#print axioms OrchardMesh.payments_checked
#print axioms OrchardMesh.place
#print axioms OrchardMesh.direct_checked
end OrchardMesh
