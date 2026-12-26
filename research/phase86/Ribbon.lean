import research.phase86.LinearSweep
import research.phase86.ColorClock
/- Time is any enumeration of the true triples monotone in the sweep
parameter. Ties in that parameter are allowed. -/
noncomputable section
namespace OrchardAudit86.Sweep
open Finset
open scoped Classical
variable {A : Type} {T : Type*}

structure Ribbon (s : Lines A) (T : Type*) where
  r : Record A T
  N : ℕ
  x : ℕ → ℝ
  z : ℕ → ℝ
  mono : Monotone x
  meet : ∀ a i, r.alive a i → s.y (x i) a = z i ∧ (s.hits (x i) (z i)).card ≤ 3
  B : ℕ
  pos : 1 ≤ B

namespace Ribbon
variable {s : Lines A} (w : Ribbon s T)
def tag (a : A) (i : ℕ) := w.r.clock a i + s.age a (w.x i) / w.B
def band (i : ℕ) := s.floorAt (w.x i) (w.z i) / w.B
def key (a : A) (i : ℕ) := (a, w.tag a i, w.band i)
def keys (a : A) := ((range w.N).filter (w.r.alive a)).image (w.key a)
def pieces := s.labels.biUnion w.keys

theorem quotient (v : ℕ) : v / w.B * w.B ≤ v ∧ v < v / w.B * w.B + w.B := by
  have h := Nat.mod_lt v w.pos
  have e := Nat.mod_add_div v w.B
  rw [mul_comm w.B] at e
  omega

theorem mono_tag (a : A) : Monotone (w.tag a) := by
  intro i j h
  exact Nat.add_le_add (w.r.increasing a h) (Nat.div_le_div_right (s.age_mono a (w.mono h)))

theorem near (a : A) {i j : ℕ} (h : w.tag a i = w.tag a j) :
    w.r.clock a i = w.r.clock a j ∧
    s.below a (w.x i) < s.below a (w.x j) + w.B ∧
    s.below a (w.x j) < s.below a (w.x i) + w.B := by
  wlog ht : i ≤ j generalizing i j
  · obtain ⟨p,q,r⟩ := this h.symm (le_of_not_ge ht)
    exact ⟨p.symm,r,q⟩
  have h₁ := w.r.increasing a ht
  have h₂ := Nat.div_le_div_right (c := w.B) (s.age_mono a (w.mono ht))
  unfold tag at h
  have eq : s.age a (w.x i) / w.B = s.age a (w.x j) / w.B := by omega
  have t := (w.quotient (s.age a (w.x i))).1
  rw [eq] at t
  have u := (w.quotient (s.age a (w.x j))).2
  have d := s.drift a (w.mono ht)
  omega

theorem location {a i} (h : w.r.alive a i) :
    w.band i * w.B ≤ s.below a (w.x i) ∧
    s.below a (w.x i) ≤ w.band i * w.B + w.B + 2 := by
  obtain ⟨e,d⟩ := w.meet a i h
  have t := s.ties e
  have z := w.quotient (s.floorAt (w.x i) (w.z i))
  unfold band
  omega

theorem narrow {a i j} (h : w.tag a i = w.tag a j)
    (u : w.r.alive a i) (v : w.r.alive a j) : w.band i < w.band j + 4 := by
  have z := w.near a h
  have x := w.location u
  have y := w.location v
  by_contra! k
  have p := Nat.mul_le_mul_right w.B k
  rw [Nat.add_mul] at p
  have := w.pos
  omega

theorem key_bound (a : A) :
    (w.keys a).card ≤ (2 * (w.r.allowed a).card + s.labels.card / w.B + 1) * 8 := by
  let L := 2 * (w.r.allowed a).card + s.labels.card / w.B + 1
  have hc : ((range L) ×ˢ (range 8)).card = L * 8 := by simp
  change _ ≤ L * 8
  rw [← hc]
  apply card_le_card_of_injOn (fun e : A × ℕ × ℕ => (e.2.1,e.2.2 % 8))
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have p := w.r.bound a i
    have q := Nat.div_le_div_right (c := w.B) (s.age_le a (w.x i))
    simp only [mem_coe,key,tag,mem_product,mem_range,L]
    omega
  · intro e he f hf eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    simp only [key,Prod.mk.injEq] at eq ⊢
    have p := w.narrow eq.1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have q := w.narrow eq.1.symm (mem_filter.mp hj).2 (mem_filter.mp hi).2
    exact ⟨trivial,eq.1,by omega⟩

theorem size :
    w.B * w.pieces.card ≤
      8*(2*w.B*(∑ a ∈ s.labels, (w.r.allowed a).card) + s.labels.card^2 + s.labels.card*w.B) := by
  have h := (card_biUnion_le (s := s.labels) (t := w.keys)).trans
    (sum_le_sum (fun a _ => w.key_bound a))
  simp only [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,mul_one] at h
  have q := Nat.mul_le_mul_left s.labels.card (Nat.div_mul_le_self s.labels.card w.B)
  unfold pieces
  nlinarith only [Nat.mul_le_mul_left w.B h,q]

end Ribbon
#print axioms Ribbon.near
#print axioms Ribbon.narrow
#print axioms Ribbon.size
end OrchardAudit86.Sweep
