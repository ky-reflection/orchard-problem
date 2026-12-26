import research.phase86.APGeoFrame
/-! Reading incidence and triple uniqueness from the original point set. -/
open Finset Orchard
namespace OrchardAudit86.APGeo
open scoped Classical
noncomputable section

variable {S : Finset Point} {p q w : Point} {x y : ℝ}

theorem linear_join {a b : ℝ} {P Q W : Vector} (hp : Represents P p)
    (hq : Represents Q q) (hw : Represents W w)
    (e : W.1 = a*P.1+b*Q.1) (f : W.2.1 = a*P.2.1+b*Q.2.1)
    (g : W.2.2 = a*P.2.2+b*Q.2.2) : w ∈ line p q := by
  have hx : w.1*W.2.2 = a*(p.1*P.2.2)+b*(q.1*Q.2.2) := by rw [hw.2.1,hp.2.1,hq.2.1,e]
  have hy : w.2*W.2.2 = a*(p.2*P.2.2)+b*(q.2*Q.2.2) := by rw [hw.2.2,hp.2.2,hq.2.2,f]
  rw [mem_line,Collinear]
  apply mul_right_cancel₀ hw.1
  linear_combination (q.1-p.1)*hy - (q.2-p.2)*hx + (q.2*p.1-q.1*p.2)*g

theorem Frame.joins (F : Frame S) (hp : p ∈ S) (hq : q ∈ S) (hw : w ∈ S)
    (ep : F.lab p = vert x) (eq : F.lab q = horiz y) (h : hits (F.lab w) x y) :
    w ∈ line p q := by
  have hp' := F.actual p hp
  have hq' := F.actual q hq
  rw [ep] at hp'
  rw [eq] at hq'
  have ec : (F.lab w).c = -(F.lab w).a*x - (F.lab w).b*y := by
    unfold hits at h
    linarith
  apply linear_join (a := (F.lab w).a) (b := (F.lab w).b) hp' hq' (F.actual w hw) <;>
    simp only [combine,vert,horiz,ec] <;> ring

theorem exact_three {r : Point} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (npq : p ≠ q) (npr : p ≠ r) (nqr : q ≠ r)
    (ht : line p q ∈ tripleLines S) (hl : r ∈ line p q)
    (hw : w ∈ S) (hi : w ∈ line p q) : w = p ∨ w = q ∨ w = r := by
  have hh : ({p,q,r} : Finset Point) = pointsOn S (line p q) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_pointsOn.mpr ⟨hp,left_mem_line _ _⟩)
        (insert_subset (mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩)
          (singleton_subset_iff.mpr (mem_pointsOn.mpr ⟨hr,hl⟩)))
    · rw [(mem_tripleLines.mp ht).2]
      simp [npq,npr,nqr]
  have hm := mem_pointsOn.mpr ⟨hw,hi⟩
  rw [← hh] at hm
  simpa using hm

theorem Frame.recover_true (F : Frame S) {r : Point} (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∈ S) (ep : F.lab p = vert x) (eq : F.lab q = horiz y)
    (h : line p q ∈ tripleLines S) (e : hits (F.lab r) x y)
    {u v : ℝ} (hu : x ≠ u) (hv : y ≠ v) (e' : hits (F.lab r) u v) :
    ∀ l ∈ F.labels, hits l x y → l = vert x ∨ l = horiz y ∨ l = F.lab r := by
  have npq : p ≠ q := by
    intro h
    exact slot_ne true x y (ep.symm.trans ((congrArg F.lab h).trans eq))
  have npr : p ≠ r := by
    intro he
    rw [← he,ep] at e'
    simp only [hits,vert] at e'
    exact hu (by linarith)
  have nqr : q ≠ r := by
    intro he
    rw [← he,eq] at e'
    simp only [hits,horiz] at e'
    exact hv (by linarith)
  intro l hl hit
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
  rcases exact_three hp hq hr npq npr nqr h (F.joins hp hq hr ep eq e) hw
    (F.joins hp hq hw ep eq hit) with he|he|he
  · exact .inl ((congrArg F.lab he).trans ep)
  · exact .inr (.inl ((congrArg F.lab he).trans eq))
  · exact .inr (.inr (congrArg F.lab he))

#print axioms linear_join
#print axioms Frame.joins
#print axioms exact_three
#print axioms Frame.recover_true
end
end OrchardAudit86.APGeo
