import Std

/- Finite counts before the interval certificate. The identities for the
   operation are the ones satisfied by (x,y) ↦ κ - x - y. No group
   classification or bound on the order of a torsion point is needed. -/
namespace OrchardLosses
set_option maxHeartbeats 4000000

variable {α : Type}
def total (A : List α) (f : α → Int) := (A.map f).sum

theorem total_add (A : List α) (f g : α → Int) :
    total A (fun x => f x + g x) = total A f + total A g := by
  induction A with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem total_perm {A B : List α} (h : A.Perm B) (f : α → Int) :
    total A f = total B f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [total, List.map_cons, List.sum_cons] at *; omega
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem total_const (A : List α) (k : Int) :
    total A (fun _ => k) = A.length * k := by
  induction A with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem total_le (A : List α) {f g : α → Int} (h : ∀ x ∈ A, f x ≤ g x) :
    total A f ≤ total A g := by
  induction A with
  | nil => simp [total]
  | cons x xs ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    have h' := h x (by simp)
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem total_eq (A : List α) {f g : α → Int} (h : ∀ x ∈ A, f x = g x) :
    total A f = total A g := by
  unfold total
  rw [List.map_congr_left h]

theorem image_nodup (A : List α) (f : α → α) (hf : ∀ x y, f x = f y → x = y)
    (ha : A.Nodup) : (A.map f).Nodup := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ha.2⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact ha.1 ((hf y x he) ▸ hy)

def row (p : α → Bool) (A : List α) : Int := (A.filter p).length
def rect (p : α → α → Bool) (A B : List α) := total A (fun x => row (p x) B)

theorem row_ones (p : α → Bool) (A : List α) :
    row p A = total A (fun y => if p y then 1 else 0) := by
  unfold row total
  induction A with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] at * <;> omega

theorem row_le {C A : List α} (hc : C.Nodup) (hs : C ⊆ A) (p : α → Bool) :
    row p C ≤ row p A := by
  have h : C.filter p ⊆ A.filter p := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hs h₁, h₂⟩
  have h' := (List.Nodup.sublist List.filter_sublist hc).length_le_of_subset h
  unfold row
  omega

theorem rect_swap (p : α → α → Bool) (hp : ∀ x y, p x y = p y x) (A B : List α) :
    rect p A B = rect p B A := by
  induction A with
  | nil =>
    have h : (fun x => row (p x) []) = (fun _ => (0:Int)) := by funext x; simp [row]
    unfold rect
    rw [h, total_const]
    simp [total]
  | cons x xs ih =>
    have h : (fun y => row (p y) (x :: xs)) =
        (fun y => (if p x y then 1 else 0) + row (p y) xs) := by
      funext y
      rw [row_ones, row_ones, hp x y]
      simp [total]
    unfold rect at *
    rw [h, total_add, ← row_ones]
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rect_le {C A : List α} (hc : C.Nodup) (hs : C ⊆ A)
    (p : α → α → Bool) (X : List α) : rect p X C ≤ rect p X A :=
  total_le X (fun x _ => row_le hc hs (p x))

theorem rect_split {A B L : List α} (h : (B ++ L).Perm A)
    (p : α → α → Bool) (Y : List α) :
    rect p B Y + rect p L Y = rect p A Y := by
  have a := total_perm h (fun x => row (p x) Y)
  simpa only [rect, total, List.map_append, List.sum_append] using a

theorem quota (f g : α → α → Bool) {A B X : List α}
    (h : B ⊆ A) (hx : X ⊆ A) (hn : X.Nodup) {k : Int}
    (hq : ∀ x ∈ A, row (fun y => f x y && !g x y) A ≤ k) :
    rect f B X ≤ B.length * k + rect g B X := by
  unfold rect
  rw [← total_const, ← total_add]
  apply total_le
  intro x hxb
  have ha := row_le hn hx (fun y => f x y && !g x y)
  have hb := hq x (h hxb)
  have hz : row (f x) X ≤ row (fun y => f x y && !g x y) X + row (g x) X := by
    rw [row_ones, row_ones, row_ones, ← total_add]
    apply total_le
    intro y _
    cases hv : f x y <;> cases hw : g x y <;> decide
  omega

variable [DecidableEq α]

def miss (A : List α) (c : α → α → α) (x y : α) : Bool := decide (c x y ∉ A)

/-- Send y in L with c (τ x) y ∈ A to the missing partner c (τ x) y
    of x. Only the sources of broken arrows are in L. -/
theorem arrow (A L : List α) (c : α → α → α) (τ : α → α)
    (hc : ∀ x y z, c x y = c x z → y = z)
    (ht : ∀ x y, c x (c (τ x) y) = τ y)
    (hn : L.Nodup) (hl : ∀ y ∈ L, τ y ∉ A) (x : α) :
    (L.length : Int) ≤ row (miss A c x) A + row (miss A c (τ x)) L := by
  let f := miss A c (τ x)
  let V := L.filter (fun y => !f y)
  have hv : V.Nodup := List.Nodup.sublist List.filter_sublist hn
  have hi : V.map (c (τ x)) ⊆ A.filter (miss A c x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have ⟨h₁,h₂⟩ := List.mem_filter.mp hy
    simp [f, miss] at h₂
    exact List.mem_filter.mpr ⟨h₂, by simp [miss, ht, hl y h₁]⟩
  have hv' := (image_nodup V (c (τ x)) (hc (τ x)) hv).length_le_of_subset hi
  rw [List.length_map] at hv'
  have hw : (L.filter f).length + V.length = L.length := by
    simpa only [List.length_append] using (List.filter_append_perm f L).length_eq
  change (L.length : Int) ≤ ((A.filter _).length : Int) + ((L.filter f).length : Int)
  omega

/-- The simultaneous loss inequalities. The letters f and g stand for
    failed pairs and nontriple pairs respectively. -/
theorem union_bound (A : List α) (c : α → α → α) (τ : α → α)
    (ha : A.Nodup) (hc : ∀ x y z, c x y = c x z → y = z)
    (hs : ∀ x y, c x y = c y x) (ht : ∀ x y, c x (c (τ x) y) = τ y)
    (hτ : ∀ x y, τ x = τ y → x = y)
    (g : α → α → Bool) (hg : ∀ x y, g x y = g y x)
    (k : Int) (hq : ∀ x ∈ A, row (fun y => miss A c x y && !g x y) A ≤ k+1) :
    let l := row (fun y => !decide (τ y ∈ A)) A
    (A.length-l)*l ≤ rect (miss A c) A A ∧
      (A.length-l)*(l-2*k-2) ≤ rect g A A := by
  let f := miss A c
  let p := fun y => decide (τ y ∈ A)
  let B := A.filter p
  let L := A.filter (fun y => !p y)
  let C := B.map τ
  have h₁ : B.Nodup := List.Nodup.sublist List.filter_sublist ha
  have h₂ : L.Nodup := List.Nodup.sublist List.filter_sublist ha
  have h₃ : C.Nodup := image_nodup B τ hτ h₁
  have hb : B ⊆ A := fun _ hx => (List.mem_filter.mp hx).1
  have hl : L ⊆ A := fun _ hx => (List.mem_filter.mp hx).1
  have hc' : C ⊆ A := by
    intro a h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hp : (B ++ L).Perm A := List.filter_append_perm p A
  have br : (B.length : Int) = A.length - (L.length : Int) := by
    have z := hp.length_eq
    rw [List.length_append] at z
    omega
  have hk : ∀ y ∈ L, τ y ∉ A := by
    intro y hy
    have z := (List.mem_filter.mp hy).2
    simpa [p] using z
  have hlow : (B.length : Int)*L.length ≤ rect f B A + rect f C L := by
    unfold rect
    change (B.length : Int)*L.length ≤ total B _ + total (B.map τ) _
    have he : total (B.map τ) (fun x => row (f x) L) =
        total B (fun x => row (f (τ x)) L) := by simp [total, Function.comp_def]
    rw [he, ← total_add, ← total_const]
    exact total_le B (fun x _ => arrow A L c τ hc ht h₂ hk x)
  have hfs : ∀ x y, f x y = f y x := by intro x y; simp [f, miss, hs x y]
  have hA := rect_split hp f A
  have hG := rect_split hp g A
  have hf' := rect_le h₃ hc' f L
  have hg' := rect_le h₃ hc' g L
  have hq₁ := quota f g (X:=A) hb (fun _ h => h) ha hq
  have hq₂ := quota f g (X:=L) hc' hl h₂ hq
  rw [rect_swap f hfs C L] at hlow hq₂
  rw [rect_swap g hg C L] at hq₂
  have hlen : C.length = B.length := List.length_map τ
  rw [hlen] at hq₂
  change ((A.length : Int)-L.length)*L.length ≤ rect f A A ∧
    ((A.length : Int)-L.length)*(L.length-2*k-2) ≤ rect g A A
  rw [← br]
  have he : (B.length : Int)*(L.length-2*k-2) =
      (B.length : Int)*L.length-2*((B.length : Int)*(k+1)) := by grind
  omega

omit [DecidableEq α] in
/-- In a closed coset, count the ordered pairs mapping to holes. -/
theorem complementary (B R : List α) (p : α → α → Bool)
    (hp : ∀ x y, p x y = p y x)
    (hu : ∀ x ∈ B ++ R, row (p x) (B ++ R) = R.length) :
    let u : Int := B.length
    let r : Int := R.length
    let DB := rect p B B
    let DR := rect (fun x y => !p x y) R R
    DB = u*r-DR ∧ r*(u-r) ≤ DB := by
  have h₁ : rect p B (B ++ R) = (B.length:Int)*R.length := by
    unfold rect
    rw [← total_const]
    exact total_eq B (fun x hx => hu x (by simp [hx]))
  have h₂ : rect p R (B ++ R) = (R.length:Int)*R.length := by
    unfold rect
    rw [← total_const]
    exact total_eq R (fun x hx => hu x (by simp [hx]))
  have h₃ : rect p R R + rect (fun x y => !p x y) R R = (R.length:Int)*R.length := by
    unfold rect
    rw [← total_add, ← total_const]
    apply total_eq
    intro x _
    have he := (List.filter_append_perm (p x) R).length_eq
    rw [List.length_append] at he
    simp only [row]
    omega
  have h₄ : 0 ≤ rect p R R := by
    have h := total_le R (f:=fun _ => 0) (g:=fun x => row (p x) R)
      (fun x _ => by unfold row; omega)
    simpa [total_const, rect] using h
  have h₅ := rect_split (A:=B++R) (B:=B) (L:=R) (.refl _) p B
  have h₆ := rect_split (A:=B++R) (B:=B) (L:=R) (.refl _) p R
  rw [rect_swap p hp B (B++R)] at h₁
  rw [rect_swap p hp R (B++R)] at h₂
  rw [rect_swap p hp B R] at h₆
  have he : (R.length:Int)*(B.length-(R.length:Int)) =
      (B.length:Int)*R.length-(R.length:Int)*R.length := by grind
  dsimp only
  omega

#print axioms OrchardLosses.union_bound
#print axioms OrchardLosses.complementary
end OrchardLosses
