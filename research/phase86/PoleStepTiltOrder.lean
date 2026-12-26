import research.phase86.PoleStepTilt

/-! Preservation of the original angular order and of exact triple columns
under the simultaneous projective tilt. -/
open Orchard Orchard.RealRows Finset
namespace OrchardAudit86.Weave
open Anchor PoleStep GP
open scoped Classical
noncomputable section
variable {S : Finset Point} {τ ε : ℝ} {L : Set Point} {p q r : Point}

theorem true_points (h : Regular S p q r) : pointsOn S (line p q) = {p,q,r} := by
  ext w
  rw [mem_pointsOn]
  simp only [mem_insert,mem_singleton]
  constructor
  · exact fun h' => (h.mem_iff h'.1).mp h'.2
  · intro e
    have hw : w ∈ S := by rcases e with rfl|rfl|rfl <;> first
      | exact h.p_mem | exact h.q_mem | exact h.r_mem
    exact ⟨hw,(h.mem_iff hw).mpr e⟩

theorem true_line (h : Regular S p q r) : line p q ∈ lines S :=
  mem_lines.mpr ⟨h.isLine,h.card.symm ▸ (by decide : 2 ≤ (3:ℕ))⟩

namespace Tilted
variable (H : Tilted S τ ε)

theorem label_mem (h : L ∈ lines S) (hp : p ∈ S) (e : p ∈ L) :
    p ∈ H.sweep.hits (loc τ ε L).1 (loc τ ε L).2 := by
  rw [H.hits h]
  exact mem_pointsOn.mpr ⟨hp,e⟩

theorem label_off (h : L ∈ lines S) (hp : p ∈ S) (e : p ∉ L) :
    ¬onAxis (Local.point H.sweep p) (loc τ ε L) := by
  intro he
  have hm : p ∈ H.sweep.hits (loc τ ε L).1 (loc τ ε L).2 :=
    mem_filter.mpr ⟨hp,he⟩
  rw [H.hits h] at hm
  exact e (mem_pointsOn.mp hm).2

theorem true_column (h : Regular S p q r) :
    Local.TrueAt H.sweep (loc τ ε (line p q)) p q r :=
  by
    refine ⟨?_,h.pq,h.pr,h.qr⟩
    rw [H.hits (true_line h),true_points h]
    ext w
    simp only [mem_insert,mem_singleton]

def inverseDirection (p : Point) (hp : p ∈ S) : M where
  a := -1
  b := ε*p.2
  c := 0
  d := scale τ ε p
  det := by simpa using H.finite p hp

theorem recover (hp : p ∈ S) (hq : q ∈ S.erase p) :
    Maps (H.inverseDirection p hp) (H.sweep.angle p q) (slope τ p q) := by
  have hq' := (mem_erase.mp hq).2
  have dn := H.finite p hp
  have en := H.finite q hq'
  have ne := (mem_erase.mp hq).1.symm
  have nd := H.cut p hp q hq' ne
  have hh : abscissa τ q*scale τ ε p - abscissa τ p*scale τ ε q = offset τ p q := by
    unfold scale abscissa offset
    ring
  have e : m τ ε q - m τ ε p = offset τ p q/(scale τ ε q * scale τ ε p) := by
    rw [m,m,div_sub_div _ _ en dn,mul_comm (scale τ ε q) (abscissa τ p),hh]
  change -1*((b τ ε p - b τ ε q)/(m τ ε q - m τ ε p))+ε*p.2 =
      slope τ p q*(0*((b τ ε p - b τ ε q)/(m τ ε q - m τ ε p))+scale τ ε p)
  rw [e,zero_mul,zero_add]
  unfold b slope
  field_simp
  unfold scale abscissa offset
  ring

theorem erase_cast {α : Type} {d e : DecidableEq α} {x p : α} {U : Finset α}
    (h : x ∈ @Finset.erase α d U p) : x ∈ @Finset.erase α e U p := by
  rw [Subsingleton.elim e d]
  exact h

theorem direction_gap (hp : p ∈ S) (hq : q ∈ S.erase p) (hr : r ∈ S.erase p)
    (g : Neighbors (columns S τ p) (slope τ p q) (slope τ p r)) :
    Neighbors (H.sweep.allAngles p) (H.sweep.angle p q) (H.sweep.angle p r) := by
  have cov : Covers (H.inverseDirection p hp) (H.sweep.allAngles p) (columns S τ p) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have hm : w ∈ S.erase p := erase_cast hw
    exact ⟨_,mem_image_of_mem (slope τ p) hm,H.recover hp hm⟩
  exact order_pullback cov (mem_image_of_mem (H.sweep.angle p) (erase_cast hq))
    (mem_image_of_mem (H.sweep.angle p) (erase_cast hr)) (H.recover hp hq) (H.recover hp hr) g

end Tilted

#print axioms true_points
#print axioms true_line
#print axioms Tilted.label_mem
#print axioms Tilted.label_off
#print axioms Tilted.true_column
#print axioms Tilted.inverseDirection
#print axioms Tilted.recover
#print axioms Tilted.erase_cast
#print axioms Tilted.direction_gap
end
end OrchardAudit86.Weave
