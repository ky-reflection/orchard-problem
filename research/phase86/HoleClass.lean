import research.phase86.HolePack

/-! Section 3.2: integer lists for a single observation anchor.
The geometric two-axis reception rule is isolated in 'AxisLaw'. -/
open Finset
namespace OrchardAudit86.Hole
open scoped Classical
noncomputable section

abbrev View := Rot × Bool
abbrev Key := View × ℤ
def views : Finset View :=
  {(.xy,true),(.xy,false),(.yz,true),(.yz,false),(.zx,true),(.zx,false)}
def slots (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) (R:ℤ)
def keys (R : ℕ) := views ×ˢ slots R

def axis (v : View) : Dir := if v.2 then first v.1 else second v.1
def mate (v : View) : Dir := if v.2 then second v.1 else first v.1
def anchor (v : View) (p : Pt) := coord (axis v) p
def indexAt (v : View) (p : Pt) := coord (mate v) p

def key (v : View) (p : Pt) : Key := (v, anchor v p)
def decode (k : Key) (t : ℤ) : Pt :=
  if k.1.2 then place k.1.1 k.2 t else place k.1.1 t k.2

def activeRole (s : Bool) : Role := if s then .B else .A

def source (T : Finset Pt) (a : Pt) (R : ℕ) (k : Key) : Finset ℤ :=
  (slots R).filter fun t => decode k t ∈ box R ∩ centered T a

def Supported (T : Finset Pt) (v : View) (u : Pt) : Prop :=
  (∃ b ∈ T, anchor v b = anchor v u) ∧ (∃ a ∈ T, indexAt v a = indexAt v u)

/-- The predicate blocked v p means that the target is an exceptional
column or its partner in the view v no longer uses the old partner axis. -/
def target (blocked : View → Pt → Prop) (T : Finset Pt) (a : Pt) (R : ℕ)
    (k : Key) : Finset ℤ :=
  (slots R).filter fun t => decode k t ∈ missing (centered T a) R ∧
    blocked k.1 (decode k t + a) ∧ Supported T k.1 (decode k t + a)

/-- If both axes are unchanged, reception is in the original group or the
opposite diagonal contains no actual center of the original group. -/
def AxisLaw (T : Finset Pt) (blocked : View → Pt → Prop) : Prop :=
  ∀ (u : Pt) (r : Rot) (d : ℤ), d ≠ 0 →
    step u r .A d ∈ T → step u r .B d ∈ T →
    ¬blocked (r,true) u → ¬blocked (r,false) u →
      u ∈ T ∨ ∀ q ∈ T, coord (lineDir r .C) q ≠ coord (lineDir r .C) u

theorem mem_views (v : View) : v ∈ views := by
  rcases v with ⟨r,s⟩
  cases r <;> cases s <;> decide

theorem views_size : views.card = 6 := by decide

theorem slots_count (R : ℕ) : (slots R).card = 2*R+1 := by
  rw [slots, Int.card_Icc]
  omega

theorem keys_count {R : ℕ} (hr : 0 < R) : (keys R).card ≤ 18*R := by
  rw [keys, card_product, views_size, slots_count]
  omega

theorem read_key (k : Key) (t : ℤ) :
    anchor k.1 (decode k t) = k.2 ∧ indexAt k.1 (decode k t) = t := by
  rcases k with ⟨⟨r,s⟩,i⟩
  cases r <;> cases s <;>
    simp [decode,place,anchor,axis,indexAt,mate,coord,first,second] <;> omega

theorem decode_key (v : View) (p : Pt) : decode (key v p) (indexAt v p) = p := by
  rcases v with ⟨r,s⟩
  rcases p with ⟨x,y⟩
  cases r <;> cases s <;>
    simp [decode,key,place,anchor,axis,indexAt,mate,coord,first,second] <;> omega

theorem key_inside {R : ℕ} {p : Pt} (hp : p ∈ box R) (v : View) :
    key v p ∈ keys R ∧ indexAt v p ∈ slots R := by
  have hr := rot_inside _ _ v.1 (mem_box.mp hp)
  refine ⟨mem_product.mpr ⟨mem_views v, ?_⟩, ?_⟩ <;>
    simp only [key,slots,mem_Icc,anchor,indexAt,axis,mate] <;>
    unfold inside at hr <;> split <;> omega

theorem step_plus (p a : Pt) (r : Rot) (i : Role) (d : ℤ) :
    step (p+a) r i d = step p r i d + a := by
  cases r <;> cases i <;> apply Prod.ext <;>
    simp only [step,place,coord,first,second,Prod.fst_add,Prod.snd_add] <;> ring

theorem paired (p : Pt) (r : Rot) (d : ℤ) :
    coord (third r) (step p r .A d) = coord (third r) (step p r .B d) ∧
    anchor (r,true) (step p r .B d) = anchor (r,true) p ∧
    anchor (r,false) (step p r .A d) = anchor (r,false) p := by
  cases r <;> simp [coord,third,step,first,second,place,anchor,axis] <;> omega

theorem source_step (v : View) (p : Pt) (d : ℤ) :
    decode (key v p) (indexAt v p - d) = step p v.1 (activeRole v.2) d := by
  rcases v with ⟨r,s⟩
  cases s <;> rfl

theorem leak {T : Finset Pt} {blocked : View → Pt → Prop} (law : AxisLaw T blocked)
    {u : Pt} {r : Rot} {d : ℤ} (hu : u ∉ T) (hd : d ≠ 0)
    (hs : ∀ i : Role, step u r i d ∈ T) :
    ∃ s : Bool, blocked (r,s) u := by
  by_contra hh
  rcases law u r d hd (hs .A) (hs .B) (fun h => hh ⟨true,h⟩) (fun h => hh ⟨false,h⟩)
    with h|h
  · exact hu h
  · exact h _ (hs .C) (step_coord u r .C d)

theorem index_range (blocked : View → Pt → Prop) (T : Finset Pt) (a : Pt) (R : ℕ)
    (k : Key) : ∀ t ∈ source T a R k ∪ target blocked T a R k, |t| ≤ (R:ℤ) := by
  intro t ht
  apply abs_le.mpr
  apply mem_Icc.mp
  rcases mem_union.mp ht with h|h
  · exact (mem_filter.mp h).1
  · exact (mem_filter.mp h).1

theorem source_list {T : Finset Pt} {a p : Pt} {R : ℕ}
    (v : View) (D : Finset ℤ)
    (hs : ∀ d ∈ D, ∀ i : Role, step p v.1 i d ∈ box R ∩ centered T a) :
    D.card ≤ (source T a R (key v p)).card := by
  apply card_le_card_of_injOn (fun d => indexAt v p - d)
  · intro d hd
    have h := hs d hd (activeRole v.2)
    rw [← source_step] at h
    apply mem_filter.mpr
    refine ⟨?_, h⟩
    have hk := (key_inside (mem_inter.mp h).1 v).2
    have eq : indexAt v (decode (key v p) (indexAt v p - d)) = indexAt v p - d :=
      (read_key (key v p) (indexAt v p - d)).2
    rw [eq] at hk
    exact hk
  · intro d _ e _ h
    change indexAt v p - d = indexAt v p - e at h
    omega


/-- From each reflected hole, choose one fixed axis pair and determine
the observing end after the axis change. Its target and all source
indices are genuine positions inside the same chosen box. -/
theorem classify {T : Finset Pt} {blocked : View → Pt → Prop}
    {a : Pt} {S : Finset Pt} {R : ℕ} (hr : 0 < R)
    (law : AxisLaw T blocked) (hw : Witness T a R S) (p : Pt) (hp : p ∈ S) :
    ∃ v : View, key v p ∈ keys R ∧
      R ≤ 20000000*(source T a R (key v p)).card ∧
      indexAt v p ∈ target blocked T a R (key v p) := by
  obtain ⟨r,D,hs,hw'⟩ := hw.2.2 p hp
  have hmiss := hw.1 hp
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hmiss
  have hn' : p+a ∉ T := fun h => hn (mem_centered.mpr h)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
  have hi (i : Role) : step (p+a) r i d ∈ T := by
    rw [step_plus]
    exact mem_centered.mp (mem_inter.mp ((hw' d hd).2 i)).2
  obtain ⟨s,hv⟩ := leak law hn' (hw' d hd).1 hi
  let v : View := (r,s)
  refine ⟨v, (key_inside hb v).1, ?_, mem_filter.mpr ⟨(key_inside hb v).2, ?_⟩⟩
  · exact hs.trans (Nat.mul_le_mul_left _
      (source_list (p := p) v D (fun d h' => (hw' d h').2)))
  · rw [decode_key]
    refine ⟨hmiss,hv,?_⟩
    have ha := (paired (p+a) r d).2
    cases s
    · exact ⟨⟨_,hi .A,ha.2⟩,⟨_,hi .B,ha.1⟩⟩
    · exact ⟨⟨_,hi .B,ha.1⟩,⟨_,hi .A,ha.2⟩⟩

#print axioms classify
#print axioms mem_views
#print axioms views_size
#print axioms slots_count
#print axioms keys_count
#print axioms read_key
#print axioms decode_key
#print axioms key_inside
#print axioms step_plus
#print axioms paired
#print axioms source_step
#print axioms leak
#print axioms index_range
#print axioms source_list
end
end OrchardAudit86.Hole
