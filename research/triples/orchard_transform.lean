import triples.orchard_losses

/- A Dyson transform with a fixed number of allowed sums. The ambient
   abelian group may be infinite and no torsion assumption is made. -/
namespace OrchardTransform
open OrchardLosses

set_option maxHeartbeats 2000000

variable {G : Type} [Lean.Grind.IntModule G] [DecidableEq G]

def size (A : List G) : Int := A.length
def shift (A : List G) (h : G) := A.map (· + h)
def meet (A B : List G) := B.filter (fun x => decide (x ∈ A))
def rest (A B : List G) := B.filter (fun x => !decide (x ∈ A))
def join (A B : List G) := A ++ rest A B

omit [Lean.Grind.IntModule G] [DecidableEq G] in
@[simp] theorem size_append (A B : List G) : size (A ++ B) = size A + size B := by
  simp [size]
omit [DecidableEq G] in
@[simp] theorem size_shift (A : List G) (h : G) : size (shift A h) = size A := by
  simp [size, shift]
omit [DecidableEq G] in
@[simp] theorem mem_shift {A : List G} {x h : G} : x ∈ shift A h ↔ x-h ∈ A := by
  simp only [shift, List.mem_map]
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [show x-h=y by grind]
  · intro h₁
    exact ⟨x-h, h₁, by grind⟩
omit [Lean.Grind.IntModule G] in
@[simp] theorem mem_meet {A B : List G} {x : G} :
    x ∈ meet A B ↔ x ∈ B ∧ x ∈ A := by simp [meet]
omit [Lean.Grind.IntModule G] in
@[simp] theorem mem_rest {A B : List G} {x : G} :
    x ∈ rest A B ↔ x ∈ B ∧ x ∉ A := by simp [rest]
omit [Lean.Grind.IntModule G] in
@[simp] theorem mem_join {A B : List G} {x : G} :
    x ∈ join A B ↔ x ∈ A ∨ x ∈ B := by
  simp only [join, List.mem_append, mem_rest]
  grind

variable {A B : List G}

omit [DecidableEq G] in
theorem shift_nodup (ha : A.Nodup) (h : G) : (shift A h).Nodup :=
  image_nodup A _ (by intros; grind) ha

omit [Lean.Grind.IntModule G] in
theorem meet_nodup (hb : B.Nodup) (A : List G) : (meet A B).Nodup :=
  List.Nodup.sublist List.filter_sublist hb

omit [Lean.Grind.IntModule G] in
theorem join_nodup (ha : A.Nodup) (hb : B.Nodup) : (join A B).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ha, List.Nodup.sublist List.filter_sublist hb, ?_⟩
  intro x hx y hy he
  exact (mem_rest.mp hy).2 (he ▸ hx)

omit [Lean.Grind.IntModule G] in
theorem partition (A B : List G) : (meet A B ++ rest A B).Perm B :=
  List.filter_append_perm _ _

omit [Lean.Grind.IntModule G] in
theorem partition' (ha : A.Nodup) (hb : B.Nodup) :
    (meet A B ++ rest B A).Perm A := by
  have e : (meet A B).Perm (meet B A) :=
    (List.perm_ext_iff_of_nodup (meet_nodup hb A) (meet_nodup ha B)).mpr
      (fun _ => by simp [and_comm])
  exact (e.append_right _).trans (partition B A)

omit [Lean.Grind.IntModule G] in
theorem balance (A B : List G) :
    size (join A B) + size (meet A B) = size A + size B := by
  have h := (partition A B).length_eq
  simp only [List.length_append] at h
  simp only [join, size, List.length_append]
  omega

omit [Lean.Grind.IntModule G] in
theorem weight (A B : List G) (p : G → Bool) :
    row p (join A B) + row p (meet A B) = row p A + row p B := by
  have h := ((partition A B).filter p).length_eq
  simp only [List.filter_append, List.length_append] at h
  simp only [join, row, List.filter_append, List.length_append]
  omega

def bad (I : List G) (κ x y : G) : Bool := decide (κ-x-y ∉ I)
def loss (I : List G) (κ : G) (A B : List G) := rect (bad I κ) A B

theorem bad_sym (I : List G) (κ x y : G) : bad I κ x y = bad I κ y x := by
  unfold bad
  rw [show κ-x-y=κ-y-x by grind]

theorem loss_sym (I : List G) (κ : G) (A B : List G) :
    loss I κ A B = loss I κ B A := rect_swap _ (bad_sym I κ) _ _

theorem loss_shift (I : List G) (κ t : G) (A B : List G) :
    loss I (κ+t) A (shift B t) = loss I κ A B := by
  unfold loss rect
  apply total_eq
  intro x _
  have e : (bad I (κ+t) x ∘ (· + t)) = bad I κ x := by
    funext y
    simp only [Function.comp_apply, bad, show κ+t-x-(y+t)=κ-x-y by grind]
  simp only [row, shift, List.filter_map, e, List.length_map]

theorem loss_nonneg (I : List G) (κ : G) (A B : List G) :
    0 ≤ loss I κ A B := by
  have q := total_le A (f := fun _ => 0) (g := fun x => row (bad I κ x) B)
    (by intro x _; simp [row])
  rw [total_const] at q
  simpa [loss, rect] using q

/-- The discarded rectangle consists of two disjoint parts of the
    symmetric difference, one for each coordinate. -/
theorem exact_split (I : List G) (κ : G) (ha : A.Nodup) (hb : B.Nodup) :
    loss I κ A B = loss I κ (join A B) (meet A B) +
      loss I κ (rest B A) (rest A B) := by
  have line (X Y Z V : List G) (h : (X ++ Y).Perm Z) :
      loss I κ Z V = loss I κ X V + loss I κ Y V :=
    (rect_split h _ _).symm
  rw [loss_sym I κ A, line _ _ _ _ (partition A B),
      loss_sym I κ (rest A B) A, line _ _ _ _ (partition' ha hb),
      line _ _ (join A B) _ (List.Perm.refl _),
      loss_sym I κ (meet A B) A, loss_sym I κ (meet A B) (rest A B)]
  omega

theorem loss_bound (I : List G) (κ : G) (ha : A.Nodup) (B : List G) :
    size B * (size A - size I) ≤ loss I κ A B := by
  rw [loss_sym]
  unfold loss rect
  have h (x : G) (_ : x ∈ B) : size A - size I ≤ row (bad I κ x) A := by
    let C := A.filter (fun y => !bad I κ x y)
    have hc : C.Nodup := List.Nodup.sublist List.filter_sublist ha
    have hsub : C.map (fun y => κ-x-y) ⊆ I := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      simpa [bad] using (List.mem_filter.mp hy).2
    have len := (image_nodup C _ (by intros; grind) hc).length_le_of_subset hsub
    rw [List.length_map] at len
    have eq : (A.filter (bad I κ x)).length + C.length = A.length := by
      simpa only [List.length_append] using (List.filter_append_perm (bad I κ x) A).length_eq
    unfold size row
    omega
  simpa [total_const, size] using total_le B (f := fun _ => size A - size I)
    (g := fun x => row (bad I κ x) A) h



/-- Number of arrows leaving a set in direction h. -/
def exits (A : List G) (h : G) (X : List G) := row (fun x => decide (x+h ∉ A)) X
def runs (A : List G) (h : G) := exits A h A

theorem cut_partition (A : List G) (h : G) {X Y Z : List G} (e : (X ++ Y).Perm Z) :
    exits A h Z = exits A h X + exits A h Y := by
  have q := (e.filter (fun x => decide (x+h ∉ A))).length_eq
  simp only [List.filter_append, List.length_append] at q
  unfold exits row
  omega

theorem cut_mono (h : G) (hs : A ⊆ B) (X : List G) :
    exits B h X ≤ exits A h X := by
  unfold exits
  rw [row_ones, row_ones]
  apply total_le
  intro x _
  by_cases e : x+h ∈ A
  · simp [e, hs e]
  simp [e]
  split <;> omega

theorem cut_common (h : G) (A B X : List G) :
    exits (join A B) h X + exits (meet A B) h X = exits A h X + exits B h X := by
  unfold exits
  rw [row_ones, row_ones, row_ones, row_ones, ← total_add, ← total_add]
  apply total_eq
  intro x _
  by_cases e : x+h ∈ A <;> by_cases f : x+h ∈ B <;> simp [e, f]

/-- Moving the common part to the second set never increases total
    variation, even if the shift used for sorting differs from h. -/
theorem submodular (ha : A.Nodup) (hb : B.Nodup) (h : G) :
    runs (join A B) h + runs (meet A B) h ≤ runs A h + runs B h := by
  have hi : A ⊆ join A B := fun _ e => mem_join.mpr (.inl e)
  have hj : B ⊆ join A B := fun _ e => mem_join.mpr (.inr e)
  have hp := partition' ha hb
  have hq := partition A B
  have hu : ((meet A B ++ rest B A) ++ rest A B).Perm (join A B) :=
    hp.append_right _
  have := cut_common h A B (meet A B)
  have := cut_mono h hi (rest B A)
  have := cut_mono h hj (rest A B)
  unfold runs
  rw [cut_partition _ _ hu, cut_partition _ _ (List.Perm.refl (meet A B ++ rest B A)),
      cut_partition A _ hp, cut_partition B _ hq]
  omega

theorem runs_shift (A : List G) (t h : G) :
    runs (shift A t) h = runs A h := by
  have e : ((fun x => decide (x+h ∉ shift A t)) ∘ (· + t)) =
      (fun x => decide (x+h ∉ A)) := by
    funext x
    simp [show x+t+h-t=x+h by grind]
  change row _ (A.map (· + t)) = _
  rw [row, List.filter_map, e, List.length_map]
  rfl

theorem moves (A : List G) (t : G) :
    size (rest A (shift A t)) = runs A t := by
  simp [size, rest, shift, List.filter_map, runs, exits, row, Function.comp_def]

omit [Lean.Grind.IntModule G] in
theorem overlap (A B : List G) : size B = size (meet A B) + size (rest A B) := by
  have h := (partition A B).length_eq
  simp only [List.length_append] at h
  unfold size
  omega

/-- A run with l positions supplies l-2 arrows internal to the common
    part. We use all such arrows directly, without choosing a partition. -/
def links (A : List G) (h : G) :=
  row (fun x => decide (x+h ∈ A ∧ x+h+h ∈ A)) A

theorem first_variation (A : List G) (h : G) :
    runs (join A (shift A h)) h + runs (meet A (shift A h)) h ≤
    size A - links A h := by
  let U := join A (shift A h)
  let V := meet A (shift A h)
  have a : runs U h ≤ runs A h := by
    have p : exits U h A = 0 := by
      simp [exits, row]
      exact fun x hx => mem_join.mpr (.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have t := cut_mono h (show shift A h ⊆ U from fun _ e => mem_join.mpr (.inr e))
      (rest A (shift A h))
    have r := cut_partition (shift A h) h (partition A (shift A h))
    have z : 0 ≤ exits (shift A h) h V := by simp [exits, row]
    change runs (shift A h) h = _ at r
    rw [runs_shift] at r
    unfold runs
    rw [cut_partition _ _ (show (A ++ rest A (shift A h)).Perm U from .refl _)]
    change 0 ≤ exits (shift A h) h (meet A (shift A h)) at z
    unfold runs at r
    omega
  have b : size V = runs V h + links A h := by
    have p := (List.filter_append_perm (fun x => decide (x+h ∈ V)) V).length_eq
    simp only [List.length_append] at p
    have g : V.filter (fun x => decide (x+h ∈ V)) =
        shift (A.filter (fun x => decide (x+h ∈ A ∧ x+h+h ∈ A))) h := by
      have e : ((fun x => decide (x+h ∈ V)) ∘ (· + h)) =
          (fun x => decide (x+h ∈ A ∧ x+h+h ∈ A)) := by
        funext x
        simp [V, show x+h+h-h=x+h by grind]
      change (List.filter _ (A.map (· + h))).filter _ = _
      rw [List.filter_map, List.filter_map, e, List.filter_filter]
      simp [shift, Bool.and_comm]
    rw [g] at p
    simp only [shift, List.length_map] at p
    have e : (fun x => !decide (x+h ∈ V)) = (fun x => decide (x+h ∉ V)) := by
      funext; simp
    rw [e] at p
    unfold size runs exits links row
    omega
  have c := overlap A (shift A h)
  rw [moves, size_shift] at c
  change runs U h + runs V h ≤ _
  change size A = size V + runs A h at c
  omega

end OrchardTransform

#print axioms OrchardTransform.exact_split
#print axioms OrchardTransform.loss_bound
#print axioms OrchardTransform.submodular
#print axioms OrchardTransform.first_variation
