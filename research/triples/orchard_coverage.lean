import triples.orchard_range

/- Arithmetic coverage of the entire incidence parameter interval.
   No comparison prices, reserves or parameter intervals have to be
   selected by the reduction in this file. -/

namespace OrchardRange
set_option maxHeartbeats 64000000
set_option maxRecDepth 45000

structure Frame where
  first : Int
  last : Int
  cut : Nat
  cap : Nat
  minPrice : Int
  maxPrice : Int
  deriving DecidableEq

def frames : List Frame := [
  ⟨283,293,98,165,1800,3000⟩,
  ⟨294,305,110,145,1800,3000⟩,
  ⟨306,333,106,135,2000,3000⟩,
  ⟨334,383,114,129,2300,3000⟩,
  ⟨384,480,129,129,2600,7000⟩,
  ⟨481,700,129,129,3400,7000⟩,
  ⟨701,1399,129,129,5000,7000⟩]

def covering (n : Int) : Frame :=
  if n ≤ 293 then ⟨283,293,98,165,1800,3000⟩
  else if n ≤ 305 then ⟨294,305,110,145,1800,3000⟩
  else if n ≤ 333 then ⟨306,333,106,135,2000,3000⟩
  else if n ≤ 383 then ⟨334,383,114,129,2300,3000⟩
  else if n ≤ 480 then ⟨384,480,129,129,2600,7000⟩
  else if n ≤ 700 then ⟨481,700,129,129,3400,7000⟩
  else ⟨701,1399,129,129,5000,7000⟩

theorem cover_bounds (n : Int) (hn : 283 ≤ n) (hlast : n ≤ 1399) :
    covering n ∈ frames ∧ (covering n).first ≤ n ∧ n ≤ (covering n).last := by
  unfold covering
  split <;> repeat' first | split | exact ⟨by decide, by dsimp; omega, by dsimp; omega⟩

def samples (f : Frame) : List Nat :=
  0 :: (List.range (f.cap-f.cut)).map (fun k => f.cut+1+k)

def index (f : Frame) (A : Nat) : Nat := if A ≤ f.cut then 0 else A

theorem index_mem (f : Frame) (A : Nat) (ha : A ≤ f.cap) : index f A ∈ samples f := by
  unfold index samples
  split
  · exact List.mem_cons_self
  · apply List.mem_cons.mpr
    right
    exact List.mem_map.mpr ⟨A-f.cut-1,List.mem_range.mpr (by omega),by omega⟩

/-- Integer price 100p, both reserve tests in their original units. -/
def reserveOK (f : Frame) (a : Int) (b : Band) : Bool :=
  let J := 193*f.first/2-701
  -- Twice the mean path count is an integer. Round only at this point.
  let cnt := max 0 ((193*f.first-1402-2*a*(f.first-a+36)+612)/9)
  let linear := max 0 (60*a-460-b.price)
  let second := a ≤ b.top ∨ J-a*(f.first-a)-162 < (a-9)*(b.top+1)
  decide second &&
    match profiles.find? (fun x => x.a == a) with
    | none => false
    | some x => decide (pay b x ≤ 250000*b.reserve ∨
                        (130 ≤ a ∧ cnt*linear ≤ 200*b.reserve))

def eligible (f : Frame) (i : Nat) (b : Band) : Bool :=
  if b.ref ≠ f.first then false
  else if b.last ≠ f.last then false
  else if b.price < f.minPrice ∨ f.maxPrice < b.price ∨ b.reserve < 0 then false
  else if i = 0 then decide (b.firstA = 0 ∧ b.top = (f.cut : Int) ∧ b.reserve = 0)
  else decide ((f.cut : Int) < b.firstA ∧ b.firstA ≤ (i:Int) ∧ (i:Int) ≤ b.lastA ∧
               9*f.last < b.firstA*b.firstA) && reserveOK f i b

/-- Does the row reach the right-hand root of the incidence constraint? -/
def finishes (f : Frame) (b : Band) : Bool := reaches f.last b

def scan (f : Frame) (i : Nat) : List Band → Int → Bool
  | [], _ => false
  | b :: bs, edge =>
    if eligible f i b then
      decide (b.l ≤ edge) && (finishes f b || scan f i bs b.r)
    else scan f i bs edge

def credentials (f : Frame) : Bool :=
  (samples f).all (fun i => scan f i bands 0)

theorem coverage : frames.all credentials = true := by decide +kernel

theorem listed (f : Frame) (A : Nat) (hf : f ∈ frames) (ha : A ≤ f.cap) :
    scan f (index f A) bands 0 = true :=
  List.all_eq_true.mp (List.all_eq_true.mp coverage f hf) _ (index_mem f A ha)

theorem eligible_ref (f : Frame) (i : Nat) (b : Band) (h : eligible f i b = true) :
    b.ref = f.first := by
  unfold eligible at h
  split at h
  · contradiction
  · omega

theorem end_ok (f : Frame) (b : Band) (n T c : Int) (hb : b ∈ bands) (hn : n ≤ f.last)
    (hc : 0 < c) (he : finishes f b = true) (hw : 0 ≤ budget b n T c) :
    T ≤ b.r*c :=
  reach_bound f.last b n T c (base_positive b hb) hn hc he hw

theorem scan_sound (f : Frame) (i : Nat) (n T c : Int)
    (hn : n ≤ f.last) (hc : 0 < c)
    (hw : ∀ b ∈ bands, eligible f i b = true → 0 ≤ budget b n T c)
    (bs : List Band) (subset : ∀ b ∈ bs, b ∈ bands) (edge : Int)
    (h : scan f i bs edge = true) (hl : edge*c ≤ T) :
    ∃ b ∈ bands, eligible f i b = true ∧ b.l*c ≤ T ∧ T ≤ b.r*c := by
  induction bs generalizing edge with
  | nil => simp [scan] at h
  | cons b bs ih =>
    have hb : b ∈ bands := subset b List.mem_cons_self
    have tail : ∀ a ∈ bs, a ∈ bands :=
      fun a ha => subset a (List.mem_cons_of_mem b ha)
    by_cases hu : eligible f i b = true
    · simp only [scan,hu,ite_true,Bool.and_eq_true,Bool.or_eq_true,
        decide_eq_true_eq] at h
      have h₁ := Int.mul_nonneg (show 0 ≤ edge-b.l by omega) (Int.le_of_lt hc)
      have e : (edge-b.l)*c = edge*c-b.l*c := by grind
      by_cases h₂ : T ≤ b.r*c
      · exact ⟨b,hb,hu,by omega,h₂⟩
      rcases h.2 with hh|hh
      · exact False.elim (h₂ (end_ok f b n T c hb hn hc hh (hw b hb hu)))
      · exact ih tail b.r hh (by omega)
    · simp only [scan,hu] at h
      exact ih tail edge h hl

end OrchardRange
#print axioms OrchardRange.coverage
#print axioms OrchardRange.scan_sound
