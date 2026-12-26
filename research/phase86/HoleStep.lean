import research.phase86.HoleBase
/-! The three reflected witnesses and the cost of failing one orientation. -/
open Finset
namespace OrchardAudit86.Hole

inductive Rot where
| xy | yz | zx
deriving DecidableEq

inductive Role where
| A | B | C
deriving DecidableEq

def first : Rot → Dir
  | .xy => .x
  | .yz => .y
  | .zx => .z

def second : Rot → Dir
  | .xy => .y
  | .yz => .z
  | .zx => .x

def third : Rot → Dir
  | .xy => .z
  | .yz => .x
  | .zx => .y

def lineDir (r : Rot) : Role → Dir
  | .A => second r
  | .B => first r
  | .C => match r with
    | .xy => .xy
    | .yz => .yz
    | .zx => .zx

def place (r : Rot) (x y : ℤ) : Pt :=
  match r with
  | .xy => (x,y)
  | .yz => (-x-y,x)
  | .zx => (y,-x-y)

def step (p : Pt) (r : Rot) (i : Role) (d : ℤ) : Pt :=
  let x := coord (first r) p
  let y := coord (second r) p
  match i with
  | .A => place r (x-d) y
  | .B => place r x (y-d)
  | .C => place r (x-d) (y-d)

def Fits (R : ℕ) (p : Pt) (r : Rot) (d : ℤ) : Prop :=
  ∀ i : Role, inBox R (step p r i d)

/-- A hole with a single fixed coordinate order and t distinct nonzero
signed shifts. All three original lattice positions must be filled. -/
def Good (R t : ℕ) (E : Finset Pt) (p : Pt) : Prop :=
  ∃ (r : Rot) (D : Finset ℤ), t ≤ D.card ∧
    ∀ d ∈ D, d ≠ 0 ∧ ∀ i : Role, inBox R (step p r i d) ∧ step p r i d ∉ E

theorem rot_inside (R : ℕ) (p : Pt) (r : Rot) (hp : inBox R p) :
    inside R (coord (first r) p) (coord (second r) p) (coord (third r) p) := by
  cases r <;> simp only [first, second, third, coord, inBox, inside] at * <;> omega

theorem place_inside (R : ℕ) (r : Rot) (x y z : ℤ) (h : inside R x y z) :
    inBox R (place r x y) := by
  cases r <;> simp only [place, inBox, inside] at * <;> omega

theorem steps_fit (R : ℕ) (p : Pt) (r : Rot) (d : ℤ)
    (h : let x := coord (first r) p
         let y := coord (second r) p
         let z := coord (third r) p
         inside R (x-d) y (z+d) ∧ inside R x (y-d) (z+d) ∧
         inside R (x-d) (y-d) (z+2*d)) :
    Fits R p r d := by
  intro i
  cases i
  · exact place_inside _ _ _ _ _ h.1
  · exact place_inside _ _ _ _ _ h.2.1
  · exact place_inside _ _ _ _ _ h.2.2

theorem step_coord (p : Pt) (r : Rot) (i : Role) (d : ℤ) :
    coord (lineDir r i) (step p r i d) = coord (lineDir r i) p := by
  cases r <;> cases i <;> simp only [lineDir, step, first, second, coord, place] <;> omega

theorem step_injective (p : Pt) (r : Rot) (i : Role) :
    Function.Injective (step p r i) := by
  intro a b h
  cases r <;> cases i <;> simp only [step, place, Prod.mk.injEq] at h <;> omega

theorem excluded_dir (r : Rot) (i : Role) : lineDir r i ≠ third r := by
  cases r <;> cases i <;> decide

theorem not_universal (i j k : Role) :
    lineDir .xy i ≠ lineDir .yz j ∨ lineDir .xy i ≠ lineDir .zx k := by
  cases i <;> cases j <;> cases k <;> decide

def hit (p : Pt) (E : Finset Pt) (r : Rot) (i : Role) (D : Finset ℤ) :=
  D.filter (fun d => step p r i d ∈ E)

theorem hit_count (p : Pt) (E : Finset Pt) (r : Rot) (i : Role) (D : Finset ℤ) :
    (hit p E r i D).card ≤ (fiber E (through (lineDir r i) p)).card := by
  apply card_le_card_of_injOn (fun d => (lineDir r i, step p r i d))
  · intro d hd
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_axes _, (mem_filter.mp hd).2⟩, ?_⟩
    exact Prod.ext rfl (step_coord p r i d)
  · intro a _ b _ h
    exact step_injective p r i (congrArg Prod.snd h)

theorem failure {R t n : ℕ} {E : Finset Pt} {p : Pt} (hp : p ∈ E)
    (hbad : ¬Good R t E p) (r : Rot) (D : Finset ℤ) (hd : t + 3*n ≤ D.card)
    (hfit : ∀ d ∈ D, d ≠ 0 ∧ Fits R p r d) :
    ∃ i : Role, through (lineDir r i) p ∈ heavy E n := by
  by_contra h
  have small (i : Role) : (hit p E r i D).card < n := by
    apply lt_of_not_ge
    intro hi
    exact h ⟨i, through_heavy hp _ _ (hi.trans (hit_count p E r i D))⟩
  let A := hit p E r .A D
  let B := hit p E r .B D
  let C := hit p E r .C D
  let F := A ∪ B ∪ C
  have hsub : F ⊆ D :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hcount : F.card ≤ 3*n := by
    have hu : F.card ≤ (A ∪ B).card + C.card := card_union_le _ _
    have hu' := card_union_le A B
    have ha : A.card < n := small .A
    have hb : B.card < n := small .B
    have hc : C.card < n := small .C
    omega
  apply hbad
  refine ⟨r, D \ F, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card hsub
    omega
  intro d hd'
  obtain ⟨hdD, hdF⟩ := mem_sdiff.mp hd'
  refine ⟨(hfit d hdD).1, fun i => ⟨(hfit d hdD).2 i, ?_⟩⟩
  intro hh
  apply hdF
  cases i
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hdD, hh⟩))))
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hdD, hh⟩))))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hdD, hh⟩))

#print axioms rot_inside
#print axioms place_inside
#print axioms steps_fit
#print axioms step_coord
#print axioms step_injective
#print axioms excluded_dir
#print axioms not_universal
#print axioms hit_count
#print axioms failure
end OrchardAudit86.Hole
