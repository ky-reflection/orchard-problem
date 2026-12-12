import triples.orchard_chain_data

/- Generic integer scalar proof applied to the chain profiles. A fixed
   nonnegative repeat charge is subtracted only after the first a paths. -/
namespace OrchardChains
open OrchardRange
set_option maxHeartbeats 320000000
set_option maxRecDepth 60000

def band (q : Box) (r : Piece) : Band :=
  ⟨q.ref,q.last,q.firstA,q.lastA,r.tax,q.top,r.l,r.r,r.price,r.reserve⟩

def afterCharge (t : Int) (x : Profile) : Profile :=
  ⟨x.a, x.grid, x.hull.map (fun e => (e.1,e.2-t*max 0 (e.1-x.a)))⟩

def adjusted (r : Piece) : List Profile := profiles.map (afterCharge r.tax)

def rowOK (q : Box) (r : Piece) : Bool :=
  let b := band q r
  decide (0 < need b b.ref ∧ 0 < deriv b ∧ (b.firstA = 0 ∨ 9 < b.firstA)) &&
  profiles.all (fun x => decide (9 < x.a) && valid b (afterCharge r.tax x))

theorem rows_checked : boxes.all (fun q => q.parts.all (rowOK q)) = true := by
  decide +kernel

theorem certified (q : Box) (r : Piece) (hq : q ∈ boxes) (hr : r ∈ q.parts) :
    Certified (adjusted r) (band q r) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rows_checked q hq) r hr
  simp only [rowOK,Bool.and_eq_true] at h
  obtain ⟨hb,hps⟩ := h
  have positive := of_decide_eq_true hb
  refine ⟨positive, ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hxy := List.all_eq_true.mp hps y hy
  simp only [Bool.and_eq_true] at hxy
  obtain ⟨h₁,h₂⟩ := hxy
  exact ⟨by change 0 < y.a-9; have h₃ := of_decide_eq_true h₁; omega,h₂⟩

def joined (q : Box) : List Piece → Int → Bool
  | [], _ => false
  | r :: rs, lo => decide (r.l ≤ lo ∧ lo < r.r) &&
    (reaches q.last (band q r) || joined q rs r.r)

theorem joins_checked : boxes.all (fun q => joined q q.parts 0) = true := by
  decide +kernel

/-- No existence of a failing comparison or choice of price is assumed. -/
def Accounts (q : Box) (n T c : Int) : Prop :=
  ∀ r ∈ q.parts, SumsFor (adjusted r) n T c (band q r)

theorem conflict (q : Box) (n T c : Int) (hq : q ∈ boxes)
    (hn : q.ref ≤ n) (hi : n ≤ q.last) (hc : 0 < c) (h : Accounts q n T c)
    (rs : List Piece) (sub : ∀ r ∈ rs, r ∈ q.parts) (lo : Int)
    (hj : joined q rs lo = true) (ht : lo*c ≤ T) : False := by
  induction rs generalizing lo with
  | nil => simp [joined] at hj
  | cons r rs ih =>
    have hr := sub r (List.mem_cons_self)
    have cert := certified q r hq hr
    have hs := h r hr
    simp only [joined,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hj
    have h₁ := Int.mul_nonneg (show 0 ≤ lo-r.l by omega) (Int.le_of_lt hc)
    have eq : (lo-r.l)*c = lo*c-r.l*c := by grind
    have hl : r.l*c ≤ T := by omega
    by_cases hu : T ≤ r.r*c
    · exact no_sums_for (band q r) n T c cert hn hc hl hu hs
    rcases hj.2 with hfinal | hnext
    · exact hu (reach_bound q.last (band q r) n T c cert.1 hi hc hfinal hs.1)
    exact ih (fun x hx => sub x (List.mem_cons_of_mem r hx)) r.r hnext (by omega)

theorem inconsistent (q : Box) (n T c : Int) (hq : q ∈ boxes)
    (hn : q.ref ≤ n) (hi : n ≤ q.last) (hc : 0 < c) (ht : 0 ≤ T) :
    ¬ Accounts q n T c := by
  intro h
  exact conflict q n T c hq hn hi hc h q.parts (fun _ hx => hx) 0
    (List.all_eq_true.mp joins_checked q hq) (by omega)

end OrchardChains
#print axioms OrchardChains.rows_checked
#print axioms OrchardChains.joins_checked
#print axioms OrchardChains.inconsistent
