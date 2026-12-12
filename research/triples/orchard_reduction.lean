import triples.orchard_267
import triples.orchard_reserve

/- Numerical exclusion starting with an incidence matrix and payments
   at the listed prices. No weights, t, scalar comparison, or common
   denominator occur in these hypotheses. -/
namespace OrchardIncidence
open OrchardRange
open OrchardChains (Box Piece active key band bucket)
set_option maxHeartbeats 8000000

structure Family (n : Int) where
  α : Type
  β : Type
  C : List α
  P : List β
  a : α → Int
  m : α → β → Int
  matrix : Matrix C P a m
  large : ∀ i ∈ C, 9 < a i
  size : (P.length:Int) ≤ n

def Bills (n : Int) (rows : List Profile → Band → Prop) : Prop :=
  ∃ F : Family n, ∀ ps b, rows ps b → Bill F.C F.a ps n b

theorem paid {n : Int} {rows : List Profile → Band → Prop} (h : Bills n rows) :
    ∃ T c : Int, 0 ≤ T ∧ 0 < c ∧ ∀ ps b, rows ps b → SumsFor ps n T c b := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨_,c,T,hc⟩ := certificate F.matrix F.large F.size
  exact ⟨T,c,hc.nn,hc.scale,fun ps b hb => sums hc (hF ps b hb)⟩

def late (n : Int) : Prop :=
  ∃ A : Nat, A ≤ (covering n).cap ∧
    Bills n (fun ps b => ps = profiles ∧ b ∈ bands ∧
      eligible (covering n) (index (covering n) A) b = true)

def middle (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    Bills (max n (bucket n).1) (fun ps b =>
      ∃ q ∈ OrchardChains.boxes, active q (key A) (bucket n).1 (bucket n).2 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ OrchardChains.payable q = true ∧
        ∃ r ∈ q.parts, ps = OrchardChains.adjusted r ∧ b = band q r)

def early (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 154 ≤ A ∧ x ≤ 42 then OrchardMesh.DirectInput n A else
      Bills (max n 268) (fun ps b =>
        ∃ q ∈ OrchardMesh.boxes, active q (key A) 268 269 = true ∧
          q.loX ≤ x ∧ x ≤ q.hiX ∧ OrchardMesh.payable q = true ∧
          ∃ r ∈ q.parts, ps = OrchardMesh.adjusted r ∧ b = band q r)

def FromMatrix (n : Int) : Prop :=
  if n ≤ 269 then early n else if n ≤ 281 then middle n
  else if n ≤ 1399 then late (max n 283) else TailInput n

theorem translate (n : Int) (h : FromMatrix n) : OrchardMesh.Input n := by
  unfold FromMatrix at h
  unfold OrchardMesh.Input OrchardChains.Input NumericalInput
  by_cases h₁ : n ≤ 269
  · rw [ite_eq_left h₁] at h ⊢
    obtain ⟨A,x,hA,ha,hx,hy,he⟩ := h
    refine ⟨A,x,hA,ha,hx,hy,?_⟩
    split
    · rename_i hd
      rw [ite_eq_left hd] at he
      exact he
    · rename_i hd
      rw [ite_eq_right hd] at he
      obtain ⟨T,c,ht,hc,hf⟩ := paid he
      exact ⟨T,c,ht,hc,fun q hq hq' hl hr hp r hmem =>
        hf _ _ ⟨q,hq,hq',hl,hr,hp,r,hmem,rfl,rfl⟩⟩
  rw [ite_eq_right h₁] at h ⊢
  by_cases h₂ : n ≤ 281
  · rw [ite_eq_left h₂] at h ⊢
    obtain ⟨A,x,hA,ha,hx,hy,he⟩ := h
    obtain ⟨T,c,ht,hc,hf⟩ := paid he
    exact ⟨A,x,T,c,hA,ha,hx,hy,ht,hc,fun q hq hq' hl hr hp r hmem =>
      hf _ _ ⟨q,hq,hq',hl,hr,hp,r,hmem,rfl,rfl⟩⟩
  rw [ite_eq_right h₂] at h ⊢
  by_cases h₃ : n ≤ 1399
  · rw [ite_eq_left h₃] at h ⊢
    obtain ⟨A,hA,he⟩ := h
    obtain ⟨T,c,ht,hc,hf⟩ := paid he
    exact ⟨A,T,c,hA,ht,hc,fun b hm hb => hf _ _ ⟨rfl,hm,hb⟩⟩
  rw [ite_eq_right h₃] at h ⊢
  exact h

theorem exclude_matrix_267 (n : Int) (hn : 267 ≤ n) : ¬ FromMatrix n :=
  fun h => OrchardMesh.exclude_from_267 n hn (translate _ h)

theorem conditional_maximum_267 (n answer witness : Int) (hn : 267 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → FromMatrix n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 :=
  OrchardMesh.conditional_maximum_267 n answer witness hn
    (fun h => translate n (reduction h)) realised count

end OrchardIncidence
#print axioms OrchardIncidence.exclude_matrix_267
#print axioms OrchardIncidence.conditional_maximum_267
