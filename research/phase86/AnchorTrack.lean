import research.phase86.AnchorPlane

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep

/-- A homogeneous parameterization of a line in the actual affine plane.
Only the integer slots used by the problem need to exist as finite labels. -/
structure Track where
  u : ℝ
  v : ℝ
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace Track
variable (F : Track)

def At (i : ℤ) (q : Point) :=
  F.w*i+F.z ≠ 0 ∧
  q.1*(F.w*i+F.z) = F.u*i+F.x ∧ q.2*(F.w*i+F.z) = F.v*i+F.y

def a (p : Point) := F.v-p.2*F.w
def b (p : Point) (m : ℤ) := F.a p * m + F.y-p.2*F.z
def c (τ : ℝ) (p : Point) := F.u-p.1*F.w + τ*F.a p
def d (τ : ℝ) (p : Point) (m : ℤ) :=
  F.c τ p * m + F.x-p.1*F.z + τ*(F.y-p.2*F.z)
def eval (τ : ℝ) (p : Point) (m : ℤ) (t : ℝ) :=
  hom (F.a p) (F.b p m) (F.c τ p) (F.d τ p m) t

variable {S : Finset Point} {τ : ℝ} {p q : Point} {m t : ℤ}

theorem evaluate (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (h : F.At (m+t) q) :
    F.c τ p * t + F.d τ p m ≠ 0 ∧ F.eval τ p m t = slope τ p q := by
  obtain ⟨dz,xz,yz⟩ := h
  have num : F.a p*t + F.b p m = (q.2-p.2)*(F.w*(↑(m+t):ℝ)+F.z) := by
    unfold b a
    push_cast at yz ⊢
    linear_combination -yz
  have den : F.c τ p*t + F.d τ p m = offset τ p q*(F.w*(↑(m+t):ℝ)+F.z) := by
    unfold d c a offset
    push_cast at yz xz ⊢
    linear_combination -xz - τ*yz
  have off := cut _ hp _ (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  refine ⟨den ▸ mul_ne_zero off dz,?_⟩
  unfold eval hom slope
  rw [num,den,mul_div_mul_right _ _ dz]

theorem nondegenerate {m t : ℤ}
    (h : F.c τ p * t + F.d τ p m ≠ 0)
    (l : F.c τ p * (t+1) + F.d τ p m ≠ 0)
    (ne : F.eval τ p m t ≠ F.eval τ p m (t+1)) :
    F.a p*F.d τ p m - F.b p m*F.c τ p ≠ 0 := by
  intro e
  have d := hom_diff (F.a p) (F.b p m) (F.c τ p) (F.d τ p m) _ _ h l
  rw [e,zero_mul] at d
  exact ne (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (mul_ne_zero h l)))

def TrueSource (S : Finset Point) (τ : ℝ) (p : Point) (i : ℤ)
    {κ : Type*} (read : ℝ → κ) (u : κ) : Prop :=
  ∃ q ∈ S.erase p, ∃ l ∈ S.erase p, ∃ r ∈ S.erase p,
    F.At i q ∧ F.At (i-1) l ∧ F.At (i+1) r ∧
    Neighbors (columns S τ p) (slope τ p q) (slope τ p l) ∧
    Neighbors (columns S τ p) (slope τ p q) (slope τ p r) ∧
    read (slope τ p q) = u

theorem read_source {κ : Type*} {read : ℝ → κ} {u : κ}
    (cut : Cut S τ) (hp : p ∈ S)
    (src : F.TrueSource S τ p (m+t) read u) :
    F.a p * F.d τ p m - F.b p m * F.c τ p ≠ 0 ∧
    F.eval τ p m t ∈ columns S τ p ∧
    (Adj (columns S τ p) (F.eval τ p m t) (F.eval τ p m (t+1)) ∧
     Adj (columns S τ p) (F.eval τ p m t) (F.eval τ p m (t-1))) ∧
    read (F.eval τ p m t) = u := by
  obtain ⟨q,hq,l,hl,r,hr,c₀,cl,cr,nl,nr,er⟩ := src
  obtain ⟨d₀,e₀⟩ := F.evaluate cut hp hq c₀
  obtain ⟨d₁,e₁⟩ := F.evaluate (m := m) (t := t+1) cut hp hr (by rw [← add_assoc]; exact cr)
  obtain ⟨_,e₂⟩ := F.evaluate (m := m) (t := t-1) cut hp hl (by rw [← add_sub_assoc]; exact cl)
  push_cast at d₁ e₁ e₂
  refine ⟨F.nondegenerate d₀ d₁ (by rw [e₀,e₁]; exact nr.2.2.1),?_⟩
  rw [e₀,e₁,e₂]
  exact ⟨nr.1,⟨⟨nr.2.1,nr.2.2.2⟩,⟨nl.2.1,nl.2.2.2⟩⟩,er⟩

def TrueTarget (S : Finset Point) (V : Finset (Set Point))
    (A : Point → Point → Set Point) (p : Point) (Q : Set Point) (i : ℤ) : Prop :=
  ∃ q ∈ S.erase p, F.At i q ∧ q ∈ Q ∧ (line p q ∈ V → A p q ≠ Q)

end Track

def Through (S : Finset Point) (V : Finset (Set Point)) (A : Point → Point → Set Point) :=
  ∀ p ∈ S, ∀ q ∈ S.erase p, line p q ∈ V → q ∈ A p q ∧ IsLine (A p q)

variable {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ}
    {A : Point → Point → Set Point}

theorem track_realized {κ : Type*} {read : Point → ℝ → κ} {idAt : ℤ → κ}
    {src tgt : Finset ℤ} {p : Point} {Q : Set Point}
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (on_axis : Through S V A)
    (hp : p ∈ S) (hQ : IsLine Q) (F : Track) (m : ℤ) (ne : src.Nonempty)
    (hs : ∀ t ∈ src, F.TrueSource S τ p (m+t) (read p) (idAt t))
    (ht : ∀ t ∈ tgt, F.TrueTarget S V A p Q (m+t)) :
    Realized S (columns S τ) (marks S V τ) read src tgt idAt := by
  have info (t : ℤ) (h : t ∈ src) := F.read_source cut hp (hs t h)
  obtain ⟨i,hi⟩ := ne
  refine ⟨p,hp,{
    a := F.a p
    b := F.b p m
    c := F.c τ p
    d := F.d τ p m
    det := (info i hi).1
    src_in := fun t h => (info t h).2.1
    adj := fun t h => (info t h).2.2.1
    test := ?_
  },fun t h => (info t h).2.2.2⟩
  apply bracket_of_change cut good prop hp hQ
  intro z hz unmarked
  obtain ⟨t,mt,eq⟩ := mem_image.mp hz
  obtain ⟨q,hq,hit,old,changed⟩ := ht t mt
  have e : slope τ p q = z := (F.evaluate cut hp hq hit).2.symm.trans eq
  have hv : line p q ∈ V := by
    by_contra hn
    exact unmarked (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hn⟩,e⟩)
  exact ⟨q,hq,e,old,(on_axis p hp q hq hv).1,(on_axis p hp q hq hv).2,changed hv⟩

#print axioms Track.evaluate
#print axioms Track.nondegenerate
#print axioms Track.read_source
#print axioms track_realized

end
end OrchardAudit86.Anchor
