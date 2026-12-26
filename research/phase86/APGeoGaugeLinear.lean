import research.phase86.AnchorCycle
import Mathlib.Tactic.LinearCombination

/-! Real homogeneous coordinate frames and a common normalization. -/
open Finset Orchard Orchard.RealRows
namespace OrchardAudit86.Cal
open Anchor APGeo
open scoped Classical
noncomputable section

abbrev Row := ℝ × ℝ × ℝ
def ev (u : Row) (p : Point) := u.1*p.1+u.2.1*p.2+u.2.2
def dot (u v : Row) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v : Row) : Row :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def det (a b c : Row) := dot a (cross b c)

theorem det_eval (a b c : Row) (p q r : Point) :
    det a b c * det (p.1,p.2,1) (q.1,q.2,1) (r.1,r.2,1) =
      det (ev a p,ev b p,ev c p) (ev a q,ev b q,ev c q) (ev a r,ev b r,ev c r) := by
  simp only [det,dot,cross,ev]
  ring

theorem det_nonzero {a b c : Row} {p q r : Point} (ap : ev a p ≠ 0) (bp : ev b p = 0)
    (cp : ev c p = 0) (aq : ev a q = 0) (bq : ev b q ≠ 0)
    (cq : ev c q = 0) (cr : ev c r ≠ 0) : det a b c ≠ 0 := by
  intro he
  have h := det_eval a b c p q r
  rw [he,zero_mul,bp,cp,aq,cq] at h
  simp only [det,dot,cross,zero_mul,mul_zero,sub_zero,add_zero] at h
  exact mul_ne_zero ap (mul_ne_zero bq cr) h.symm

def norm (a b c : ℝ) : Label :=
  if a = 0 then
    if b = 0 then ⟨0,0,1⟩ else ⟨0,1,c/b⟩
  else ⟨1,b/a,c/a⟩

theorem normal (a b c : ℝ) : Normal (norm a b c) := by
  unfold norm
  split_ifs <;> simp [Normal]

theorem proportional {a b c : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ a = k*(norm a b c).a ∧ b = k*(norm a b c).b ∧
      c = k*(norm a b c).c := by
  by_cases hn : a = 0
  · by_cases hb : b = 0
    · have hc := (hne.resolve_left (not_not.mpr hn)).resolve_left (not_not.mpr hb)
      exact ⟨c,hc,by simp [norm,hn,hb]⟩
    exact ⟨b,hb,by simp [norm,hn,hb,mul_div_cancel₀ _ hb]⟩
  exact ⟨a,hn,by simp [norm,hn,mul_div_cancel₀ _ hn]⟩

def comb (a b c : Row) := combine (cross b c) (cross c a) (cross a b)
theorem coordinate (a b c : Row) (p : Point) :
    comb a b c ⟨ev a p,ev b p,ev c p⟩ = (det a b c*p.1,det a b c*p.2,det a b c) := by
  simp only [comb,combine,det,dot,cross,ev,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem nonzero {a b c : Row} (hd : det a b c ≠ 0) (p : Point) :
    ev a p ≠ 0 ∨ ev b p ≠ 0 ∨ ev c p ≠ 0 := by
  by_contra! h
  have he := coordinate a b c p
  rw [h.1,h.2.1,h.2.2] at he
  apply hd
  simpa [comb,combine] using (congrArg (fun x : Row => x.2.2) he).symm

theorem actual {a b c : Row} (hd : det a b c ≠ 0) (p : Point) :
    Represents (comb a b c (norm (ev a p) (ev b p) (ev c p))) p := by
  obtain ⟨k,hk,ha,hb,hc⟩ := proportional (nonzero hd p)
  let l := norm (ev a p) (ev b p) (ev c p)
  let v := comb a b c l
  have he : (k*v.1,k*v.2.1,k*v.2.2) = (det a b c*p.1,det a b c*p.2,det a b c) := by
    rw [← coordinate]
    change _ = comb a b c ⟨ev a p,ev b p,ev c p⟩
    change ev a p = k*l.a at ha
    change ev b p = k*l.b at hb
    change ev c p = k*l.c at hc
    rw [ha,hb,hc]
    simp only [v,comb,combine,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  simp only [Prod.mk.injEq] at he
  have hn : v.2.2 ≠ 0 := fun e => hd (by rw [←he.2.2,e,mul_zero])
  change Represents v p
  refine ⟨hn,mul_left_cancel₀ hk ?_,mul_left_cancel₀ hk ?_⟩
  · linear_combination p.1*he.2.2 - he.1
  · linear_combination p.2*he.2.2 - he.2.1

theorem recover {a b c : Row} {l : Label} {p : Point}
    (h : Represents (comb a b c l) p) :
    ev a p*(comb a b c l).2.2 = l.a*det a b c ∧
    ev b p*(comb a b c l).2.2 = l.b*det a b c ∧
    ev c p*(comb a b c l).2.2 = l.c*det a b c := by
  have e (x : Row) : ev x p * (comb a b c l).2.2 = dot x (comb a b c l) := by
    unfold ev dot
    linear_combination x.1*h.2.1 + x.2.1*h.2.2
  rw [e,e,e]
  simp only [comb,combine,dot,det,cross]
  exact ⟨by ring,by ring,by ring⟩

#print axioms det_eval
#print axioms det_nonzero
#print axioms normal
#print axioms proportional
#print axioms coordinate
#print axioms nonzero
#print axioms actual
#print axioms recover
end
end OrchardAudit86.Cal
