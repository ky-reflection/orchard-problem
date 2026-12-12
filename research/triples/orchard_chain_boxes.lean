import triples.orchard_chain_data

/- Check all payments in a parameter box, including the signed division
   in the twice-mean bound, and cover the integer x interval by scanning
   the boxes in table order. -/
namespace OrchardChains
open OrchardRange
set_option maxHeartbeats 480000000
set_option maxRecDepth 65000

def ints (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map fun (i : Nat) => lo+(i : Int)

def J2 (n : Int) : Int := 193*(n - if n%3 = 0 then 2 else 0)-1402

def second (n a : Int) : Int :=
  (J2 n / 2 - a*(n-a) - 162)/(a-9)

/-- Allow x=33 when no other integral cubic has more than 33 exterior
    points. The last branch is rounded *up* in a single cut system. -/
def residual (n a x : Int) : Int :=
  let k := n-a
  let L := 9*(k/x) + min 9 (k%x)
  let b := if x = 33 then 0 else x
  let M := max 0 (a*k-k*(k-1))
  max (max (a*L) ((a-9)*b+9*L)) (M+(a*k-M + (x-8)-1)/(x-8))

def twice (n a x : Int) : Int :=
  (J2 n-2*a*(n-a)-2*residual n a x)/9

def limit (q : Box) (a : Int) : Int :=
  (ints (q.ref-1) q.last).foldl (fun v n =>
    (ints q.loX q.hiX).foldl (fun w x => max w (twice n a x)) v) 0

/-- The first comparison reserves E_(p+tax) plus tax times the bound.
    The second uses the maximum ratio of directions to paths. -/
def reserveOK (z : Profile) (C : Int) (r : Piece) : Bool :=
  let left := 2*r.reserve-r.tax*C
  decide (0 ≤ left) &&
    (z.hull.all (fun y => decide (2*(100*y.2-(r.price+100*r.tax)*y.1) ≤ 100*left))
     || z.hull.all (fun y => decide (C*(100*y.2-r.price*y.1) ≤ 200*r.reserve*y.1)))

def sizeOK (q : Box) (a : Int) : Bool :=
  let C := limit q a
  (ints (q.ref-1) q.last).all (fun n =>
    decide (min a (min (q.hiX+9) (second n a)) ≤ q.top)) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => q.parts.all (reserveOK z C)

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

def active (q : Box) (a lo hi : Int) : Bool :=
  decide (q.ref = lo ∧ q.last = hi ∧ q.firstA ≤ a ∧ a ≤ q.lastA)

def coverX (a lo hi : Int) : List Box → Int → Bool
  | [], _ => false
  | q :: qs, edge =>
     if active q a lo hi && decide (q.loX ≤ edge ∧ edge ≤ q.hiX) then
       decide (160 ≤ q.hiX) || coverX a lo hi qs (q.hiX+1)
     else coverX a lo hi qs edge

def frames : List (Int × Int) := [(271,272),(274,275),(277,281)]

def bucket (n : Int) : Int × Int :=
  if n ≤ 272 then (271,272) else if n ≤ 275 then (274,275) else (277,281)

def key (A : Int) : Int := if A ≤ 89 then 0 else A

theorem x_checked :
    frames.all (fun f => (0 :: ints 90 160).all (fun a =>
      coverX a f.1 f.2 boxes 33)) = true := by decide +kernel

theorem index_mem (A : Int) (ha : A ≤ 160) : key A ∈ 0 :: ints 90 160 := by
  unfold key
  split
  · exact List.mem_cons_self
  · apply List.mem_cons.mpr
    right
    unfold ints
    exact List.mem_map.mpr ⟨(A-90).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem coverX_sound (a lo hi x : Int) (hx : x ≤ 160)
    (qs : List Box) (edge : Int) (he : edge ≤ x)
    (h : coverX a lo hi qs edge = true) :
    ∃ q ∈ qs, active q a lo hi = true ∧ q.loX ≤ x ∧ x ≤ q.hiX := by
  induction qs generalizing edge with
  | nil => simp [coverX] at h
  | cons q qs ih =>
    simp only [coverX] at h
    have tail : ∀ v, v ≤ x → coverX a lo hi qs v = true →
        ∃ z ∈ q :: qs, active z a lo hi = true ∧ z.loX ≤ x ∧ x ≤ z.hiX := by
      intro v hv hs
      obtain ⟨z,hz,hz'⟩ := ih v hv hs
      exact ⟨z,List.mem_cons_of_mem q hz,hz'⟩
    split at h
    · rename_i good
      simp only [Bool.and_eq_true] at good
      obtain ⟨h₁,h₂⟩ := good
      have h₃ := of_decide_eq_true h₂
      by_cases hu : x ≤ q.hiX
      · exact ⟨q,List.mem_cons_self,h₁,by omega,hu⟩
      simp only [Bool.or_eq_true] at h
      rcases h with hh|hh
      · have := of_decide_eq_true hh
        omega
      exact tail (q.hiX+1) (by omega) hh
    · exact tail edge he h

theorem place (n A x : Int) (hl : 270 ≤ n) (hu : n ≤ 281)
    (ha : A ≤ 160) (hx : 33 ≤ x) (hy : x ≤ 160) :
    ∃ q ∈ boxes, active q (key A) (bucket n).1 (bucket n).2 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref ≤ max n (bucket n).1 ∧
        max n (bucket n).1 ≤ q.last ∧ payable q = true := by
  have hf : bucket n ∈ frames ∧ n ≤ (bucket n).2 ∧ (bucket n).1 ≤ (bucket n).2 ∧
      (bucket n).1-1 ≤ n := by
    unfold bucket
    split
    · exact ⟨by decide,by dsimp; omega,by decide,by dsimp; omega⟩
    · split <;> exact ⟨by decide,by dsimp; omega,by decide,by dsimp; omega⟩
  have scan := List.all_eq_true.mp (List.all_eq_true.mp x_checked _ hf.1) _ (index_mem A ha)
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := coverX_sound _ _ _ _ hy boxes _ hx scan
  have hh := h₁
  unfold active at hh
  have eq := of_decide_eq_true hh
  refine ⟨q,hq,h₁,h₂,h₃,?_,?_,List.all_eq_true.mp payments_checked q hq⟩ <;> omega

end OrchardChains
#print axioms OrchardChains.payments_checked
#print axioms OrchardChains.x_checked
#print axioms OrchardChains.place
