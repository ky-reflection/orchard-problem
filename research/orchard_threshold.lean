import Std

/-!
Arithmetic lemmas for the global orchard threshold. The geometric incidence
and strip-cover statements in the manuscript are the inputs to these lemmas.
-/

namespace OrchardThreshold

/-- The four-position chain at a degree-six corner of a nontriangular face. -/
theorem exterior_corner_budget (left first second right : Bool) :
    let ends : Nat := (if left then 1 else 0) + (if right then 1 else 0)
    let occupied : Nat := ends + (if first then 1 else 0) + (if second then 1 else 0)
    let adjacent : Nat := (if left && first then 1 else 0) +
      (if first && second then 1 else 0) + (if second && right then 1 else 0)
    let blocked : Nat := (if !left && !first then 1 else 0) +
      (if !right && !second then 1 else 0)
    2 * occupied + blocked ≤ 3 + ends + adjacent ∧
      5 * occupied + blocked ≤ 9 + 4 * ends + adjacent := by
  cases left <;> cases first <;> cases second <;> cases right <;> decide

/-- An active side with a regular exterior triangle pays one interval. -/
theorem nontriangular_face_budget (active adjacent mixed ends exterior blocked shared : Int)
    (hsides : 2 * adjacent = 2 * active + mixed)
    (hgood : 2 * active - mixed - 2 * shared ≤ 2 * (ends - exterior + blocked))
    (hexterior : exterior ≤ adjacent) :
    6 * active - adjacent + exterior - ends - blocked ≤ 4 * active + shared ∧
      2 * (15 * active - adjacent + 4 * exterior - ends - blocked) ≤
        32 * active + 3 * mixed + 2 * shared := by
  constructor <;> omega

/-- Duplicate corner stars pay for the duplicated joins and for shared nontriangular sides. -/
theorem face_dedup_budget (active shared duplicateCorners mixed : Int)
    (hduplicates : shared ≤ duplicateCorners) :
    4 * active + 2 * shared + shared - 3 * duplicateCorners + mixed ≤ 4 * active + mixed := by
  omega

/-- Duplicate active corner stars pay for doubled deductions on both types of side. -/
theorem face_edge_dedup_budget (active shared sharedMixed duplicateCorners mixed : Int)
    (hduplicates : 2 * shared + sharedMixed ≤ 2 * duplicateCorners)
    (hshared : 0 ≤ shared) (hmixed : 0 ≤ sharedMixed) :
    32 * active + 3 * mixed + 4 * shared + 2 * (shared + sharedMixed - 6 * duplicateCorners)
      ≤ 32 * active + 3 * mixed := by omega

/-- Duplicated star edges pay star requests and the half-edge face charges. -/
theorem shared_star_edge_budget (neighbors fourRequests twoRequests faceRequests : Int)
    (hneighbors : 2 ≤ neighbors) (hfour : 0 ≤ fourRequests) (htwo : 0 ≤ twoRequests)
    (hface : 0 ≤ faceRequests)
    (hsum : fourRequests + twoRequests + faceRequests ≤ neighbors)
    (higher : 0 < fourRequests → fourRequests + twoRequests + faceRequests ≤ neighbors - 1) :
    8 * fourRequests + 4 * twoRequests + faceRequests ≤ 8 * (neighbors - 1) := by
  by_cases h : 0 < fourRequests
  · have h' := higher h
    omega
  · omega

def adjacentGood : List Bool → Nat
  | a :: b :: rest => (if a && b then 1 else 0) + adjacentGood (b :: rest)
  | _ => 0

private theorem chain_with_first (positions : List Bool) :
    2 * positions.count true ≤ positions.length + adjacentGood positions +
      (if positions.headD false then 1 else 0) := by
  induction positions with
  | nil => simp [adjacentGood]
  | cons first rest ih =>
    cases rest with
    | nil => cases first <;> decide
    | cons second tail =>
      cases first <;> cases second <;>
        simp [adjacentGood] at ih ⊢ <;> omega

/-- In a chain of length k with j occupied positions, at least 2j - k - 1 pairs meet. -/
theorem adjacent_good_lower (positions : List Bool) :
    2 * positions.count true ≤ positions.length + adjacentGood positions + 1 := by
  have h := chain_with_first positions
  split at h <;> omega

/-- Dropping the empty designated ends leaves the adjacency count unchanged. -/
theorem new_neighbor_budget (chain occupied adjacent designated ends : Int)
    (ho : occupied ≤ chain - designated + ends)
    (ha : 2 * occupied - (chain - designated + ends) - 1 ≤ adjacent) :
    2 * occupied - adjacent ≤ chain + 1 - designated + ends ∧
      5 * occupied - adjacent ≤ 4 * chain + 1 - 4 * designated + 4 * ends := by
  constructor <;> omega

/-- Installing the shared outer stars first pays for all occupied designated ends. -/
theorem outer_star_budget (intervals edges intervalBase edgeBase occupied exterior : Int)
    (hi : intervals ≤ intervalBase + occupied) (he : edges ≤ edgeBase + 4 * occupied)
    (hcount : exterior ≤ occupied) :
    intervals - 2 * occupied + exterior ≤ intervalBase ∧
      edges - 5 * occupied + 4 * exterior ≤ edgeBase + 3 * exterior := by
  constructor <;> omega

/-- First-neighbor and outer-star counts at an exceptional vertex. -/
theorem exceptional_vertex_budget (i c f inert adjacent triangles : Int)
    (ha : 2 * c - 2 * i - f + inert ≤ adjacent)
    (ht : 2 * c - 2 * f + inert ≤ triangles) :
    i + 8 * c - 3 * adjacent - triangles ≤ 7 * i + 5 * f - 4 * inert ∧
      2 * i + 26 * c - 6 * adjacent - 4 * triangles ≤ 14 * i + 6 * c + 14 * f - 10 * inert := by
  constructor <;> omega

/-- A spanning tree containing a higher-degree center pays the degree-four incidences. -/
theorem noncentral_tree_credit (ordinary higher incidences treeEdges : Int)
    (hhigher : 1 ≤ higher) (hincidences : incidences ≤ 2 * ordinary)
    (htree : treeEdges + 1 = ordinary + higher) :
    incidences ≤ 2 * treeEdges := by omega

/-- The local interval estimate when the two regular neighbors are consecutive. -/
theorem consecutive_regular_neighbors (f inert adjacent triangles : Int)
    (ha : 1 - f ≤ adjacent) (ht : 4 - 2 * f + inert ≤ triangles) :
    2 + 8 * 2 - 3 * adjacent - triangles ≤ 11 + 5 * f - inert := by omega

/-- Per-line coefficients on multiplicities at least five. -/
theorem rich_line_coefficients (degree pairs : Int) (hdegree : 5 ≤ degree)
    (hpairs : 2 * pairs = degree * (degree - 1)) :
    10 * (48 - 9 * degree) ≤ 3 * pairs ∧
      5 * (192 - 38 * degree) ≤ pairs ∧
      5 * (2 * (192 - 38 * degree) + degree * (degree - 3)) ≤ 12 * pairs := by
  have h0 := Int.mul_le_mul_of_nonneg_right hdegree (show 0 ≤ degree - 1 by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left (show 4 ≤ degree - 1 by omega) (by omega : 0 ≤ (5 : Int))
  have h2 := Int.mul_le_mul_of_nonneg_left (show degree - 3 ≤ degree - 1 by omega)
    (show 0 ≤ degree by omega)
  exact ⟨by omega, by omega, by omega⟩

/-- A counterexample spends at least four fewer pairs outside triples. -/
theorem strict_pair_budget (n basePairs triples defect : Int)
    (hbase : 2 * basePairs = n * (n - 3)) (htriples : basePairs / 3 + 2 ≤ triples)
    (hcount : 2 * defect = n * (n - 1) - 6 * triples) :
    defect ≤ n - 4 := by
  have heq : n * (n - 1) = n * (n - 3) + 2 * n := by grind
  omega

/-- The Euler constants and the strict pair budget both lower the total charges. -/
theorem defect_budgets (n ordinary fourPairs richPairs intervals edges charge
    intervalFour intervalRich edgeFour edgeRich chargeFour chargeRich : Int)
    (hpair : ordinary + fourPairs + richPairs ≤ n - 4)
    (hintervals : intervals ≤ 24 * ordinary + intervalFour + intervalRich - 48)
    (hedges : edges ≤ 102 * ordinary + edgeFour + edgeRich - 192)
    (hcharge : charge ≤ 202 * ordinary + chargeFour + chargeRich - 384)
    (hiFour : intervalFour ≤ 24 * fourPairs) (hiRich : 10 * intervalRich ≤ 3 * richPairs)
    (heFour : edgeFour ≤ 102 * fourPairs) (heRich : 5 * edgeRich ≤ richPairs)
    (hqFour : chargeFour ≤ 202 * fourPairs) (hqRich : 5 * chargeRich ≤ 12 * richPairs) :
    10 * intervals ≤ 240 * n - 237 * richPairs - 1440 ∧
      5 * edges ≤ 510 * n - 509 * richPairs - 3000 ∧
      5 * charge ≤ 1010 * n - 998 * richPairs - 5960 := by
  exact ⟨by omega, by omega, by omega⟩

/-- Affine interpolation after clearing the positive denominator of the budget share. -/
theorem affine_from_endpoints (first last goal used total : Int)
    (hused : 0 ≤ used) (hrest : used ≤ total)
    (hfirst : goal ≤ first) (hlast : goal ≤ last) :
    total * goal ≤ (total - used) * first + used * last := by
  have h0 := Int.mul_le_mul_of_nonneg_left hfirst (show 0 ≤ total - used by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left hlast hused
  simp only [Int.sub_mul] at h0 ⊢
  omega

private def markedFollowedBy (state wrap : Bool) : List Bool → Nat
  | [] => 0
  | here :: rest =>
    (if here && (rest.head?.getD wrap == state) then 1 else 0) + markedFollowedBy state wrap rest

private theorem marked_partition (positions : List Bool) (wrap : Bool) :
    positions.count true = markedFollowedBy true wrap positions + markedFollowedBy false wrap positions := by
  induction positions with
  | nil => simp [markedFollowedBy]
  | cons here rest ih =>
    cases here <;> cases hnext : rest.head?.getD wrap <;> simp [markedFollowedBy, hnext, ih] <;> omega

/-- On a cycle, marked edges split into internal vertices and exits into unmarked blocks. -/
theorem internal_marked_vertices (positions : List Bool) :
    positions.count true - markedFollowedBy false (positions.headD false) positions =
      markedFollowedBy true (positions.headD false) positions := by
  have h := marked_partition positions (positions.headD false)
  omega

/-- Every internal marked vertex contributes at least one partner. -/
theorem marked_partner_lower (edges intervals partners : Int)
    (hintervals : 2 * intervals ≤ edges) (hpartners : edges - intervals ≤ partners) :
    intervals ≤ partners := by omega

/-- Each rich line contributes at least ten pairs, so the rich share has a gap at zero. -/
theorem rich_line_pair_floor (size pairs : Int) (hsize : 5 ≤ size)
    (hpairs : 2 * pairs = size * (size - 1)) : 10 ≤ pairs := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hsize (show 0 ≤ size - 1 by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show 4 ≤ size - 1 by omega) (by decide : 0 ≤ (5 : Int))
  omega

theorem rich_pair_share_gap (charges : List Int) (hcharges : ∀ charge ∈ charges, 10 ≤ charge) :
    charges.sum = 0 ∨ 10 ≤ charges.sum := by
  induction charges with
  | nil => exact Or.inl rfl
  | cons charge rest ih =>
    have hhead := hcharges charge (by simp)
    have htail := ih (fun c hc => hcharges c (by simp [hc]))
    simp only [List.sum_cons]
    omega

theorem internal_partner_budgets (n rich intervals partners : Int)
    (hr : 10 * intervals ≤ 240 * n - 237 * rich - 1440)
    (hq : 5 * (partners + 2 * intervals) ≤ 1010 * n - 998 * rich - 5960) :
    10 * (114 * intervals + partners) ≤ 28900 * n - 28540 * rich - 173200 ∧
      5 * (18 * intervals + partners) ≤ 2930 * n - 2894 * rich ∧
      10 * (27 * intervals + partners) ≤ 8020 * n - 7921 * rich - 47920 ∧
      10 * (36 * intervals + partners) ≤ 10180 * n - 10054 * rich - 60880 ∧
      5 * (42 * intervals + partners) ≤ 5810 * n - 5738 * rich - 34760 ∧
      10 * (45 * intervals + partners) ≤ 12340 * n - 12187 * rich - 73840 ∧
      2 * (9 * intervals + partners) ≤ 740 * n - 731 * rich - 4400 ∧
      5 * (8 * intervals + partners) ≤ 1730 * n - 1709 * rich := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A pencil line contributes at most two partners plus one fifth of its nontriple pairs. -/
theorem pencil_line_budget (partners defect : Int) (hpartners : 1 ≤ partners)
    (hdefect : 0 ≤ defect)
    (hcount : partners ≠ 2 → 2 * defect = partners * (partners + 1)) :
    5 * (partners - 2) ≤ defect ∧ partners * partners ≤ 2 * defect + 4 := by
  by_cases h : partners = 2
  · subst partners
    omega
  have hbudget := hcount h
  have hquadratic : 0 ≤ (partners - 4) * (partners - 5) := by
    by_cases hsmall : partners ≤ 4
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have hlinear : (partners - 4) * (partners - 5) = partners * (partners + 1) - 10 * (partners - 2) := by grind
  have hsquare : partners * (partners + 1) = partners * partners + partners := by grind
  omega

theorem pencil_has_fifteen_vertices (n vertices : Int) (hn : 36 ≤ n)
    (hbudget : 5 * (n - 1 - 2 * vertices) ≤ n - 4) :
    15 ≤ vertices := by omega

private theorem sum_square_le_length (weights : List Int) :
    weights.sum * weights.sum ≤ (weights.length : Int) * (weights.map (fun w => w * w)).sum := by
  induction weights with
  | nil => simp
  | cons w rest ih =>
    by_cases hempty : rest = []
    · subst rest
      simp
    have hn : 0 < (rest.length : Int) := by cases rest <;> simp_all
    let len : Int := rest.length
    let sum := rest.sum
    let squares := (rest.map (fun x => x * x)).sum
    change sum * sum ≤ len * squares at ih
    simp only [List.sum_cons, List.map_cons, List.length_cons, Int.natCast_succ]
    change (w + sum) * (w + sum) ≤ (len + 1) * (w * w + squares)
    have hpos : 0 < len := hn
    have hprev := Int.mul_nonneg (show 0 ≤ len + 1 by omega) (show 0 ≤ len * squares - sum * sum by omega)
    have hsq : 0 ≤ (len * w - sum) * (len * w - sum) := by
      by_cases h : 0 ≤ len * w - sum
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hid : len * ((len + 1) * (w * w + squares) - (w + sum) * (w + sum)) =
        (len + 1) * (len * squares - sum * sum) + (len * w - sum) * (len * w - sum) := by grind
    by_cases h : (w + sum) * (w + sum) ≤ (len + 1) * (w * w + squares)
    · exact h
    have hneg := Int.mul_neg_of_pos_of_neg hpos
      (show (len + 1) * (w * w + squares) - (w + sum) * (w + sum) < 0 by omega)
    omega

/-- Four distinct pencil lines carry a shared squared-partner budget. -/
theorem four_marked_vertices (n : Int) (weights : List Int) (hlen : weights.length ≤ 4)
    (hsquares : (weights.map (fun w => w * w)).sum ≤ 2 * n + 8)
    (hn : 4 ≤ n) :
    weights.sum * weights.sum ≤ 8 * n + 32 := by
  have hcs := sum_square_le_length weights
  have hl : (weights.length : Int) ≤ 4 := by omega
  have hnonneg : 0 ≤ (weights.length : Int) := by omega
  have htotal := Int.le_trans
    (Int.mul_le_mul_of_nonneg_left hsquares hnonneg)
    (Int.mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * n + 8 by omega))
  omega

/-- Four marked vertices and a trim account for all points missed by one strip. -/
theorem short_mark_load (n partners missed : Int) (hn : 266 ≤ n)
    (hmax : partners * partners ≤ 8 * n + 32) (hmissed : missed ≤ partners + 8) :
    4 * missed < n - 48 := by
  have hbound : 4 * partners < n - 80 := by
    by_cases h : 4 * partners < n - 80
    · exact h
    have hle : n - 80 ≤ 4 * partners := by omega
    have hprod := Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ n - 80 by omega))
      (Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ 4 * partners by omega))
    have hgap := Int.mul_nonneg (show 0 ≤ n - 266 by omega) (show 0 ≤ n - 22 by omega)
    have hpoly : (n - 80) * (n - 80) - 16 * (8 * n + 32) =
        (n - 266) * (n - 22) + 36 := by grind
    have hscale : (4 * partners) * (4 * partners) = 16 * (partners * partners) := by grind
    omega
  omega

/-- The one-strip case finds a large component and excludes short marks at eligible outside points. -/
theorem short_mark_component (n missed linePoints a : Int)
    (hmissed : 4 * missed < n - 48) (hline : 12 * linePoints ≤ 5 * n + 144)
    (hcovered : n - missed - linePoints ≤ a) : n < 3 * a := by omega

theorem short_mark_exclusion (n missed a : Int) (hn : 0 ≤ n)
    (hmissed : 4 * missed < n - 48) (hintersection : a ≤ missed + 9) :
    3 * a < n := by omega

/-- The pivot can be chosen with at most twenty-five intervals. -/
theorem pivot_budget (n rich r partners : Int) (hn : 0 < n) (hrich : 0 ≤ rich)
    (hpartners : r ≤ partners)
    (hscore : (10 * n) * (114 * r + partners) ≤ 28900 * n - 28540 * rich - 173200) :
    r ≤ 25 ∧ n * partners ≤ (2890 - 114 * r) * n - 2854 * rich - 17320 := by
  have hscale : (10 * n) * (114 * r + partners) = 10 * (n * (114 * r + partners)) := by grind
  have hbound : 115 * r ≤ 2890 := by
    by_cases h : 115 * r ≤ 2890
    · exact h
    · have hlt := Int.mul_lt_mul_of_pos_left
        (show 2890 < 114 * r + partners by omega) hn
      have hcomm : n * 2890 = 2890 * n := Int.mul_comm _ _
      omega
  have hsplit : n * (114 * r + partners) = (114 * r) * n + n * partners := by grind
  have heq : (2890 - 114 * r) * n = 2890 * n - (114 * r) * n := by grind
  constructor <;> omega

/-- The pivot rebate can be used at the fixed threshold after rescaling. -/
theorem pivot_missing_scaled (n rich r missed scale : Int) (hn : scale ≤ n)
    (hscale0 : 0 < scale) (hscaleMax : 3 * scale ≤ 17320)
    (hr : r ≤ 25) (hrich0 : 0 ≤ rich) (hmissed : 0 ≤ missed)
    (hcharge : n * missed ≤ (2890 - 114 * r) * n - 2854 * rich - 17320) :
    scale * missed ≤ (2887 - 114 * r) * n - 2554 * rich := by
  let allowance := (2890 - 114 * r) * n - 2854 * rich
  have hcharge' : n * missed ≤ allowance - 17320 := hcharge
  have hsplit : (2887 - 114 * r) * n - 2554 * rich = allowance - 3 * n + 300 * rich := by
    dsimp [allowance]; grind
  rw [hsplit]
  by_cases hrich : n ≤ 100 * rich
  · have hscaled := Int.mul_le_mul_of_nonneg_right hn hmissed
    omega
  · have hbound := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ n by omega)
    have hallowance : 6 * n ≤ allowance := by
      have hsplit' : (2890 - 114 * r) * n = 2890 * n - 114 * (r * n) := by grind
      dsimp [allowance]
      omega
    have hnonneg := Int.mul_nonneg (show 0 ≤ n - scale by omega)
      (show 0 ≤ allowance - 3 * n - 3 * scale by omega)
    have hdifference : n * (allowance - 3 * n) - scale * (allowance - 17320) =
        (n - scale) * (allowance - 3 * n - 3 * scale) + scale * (17320 - 3 * scale) := by grind
    have hf := Int.mul_nonneg (show 0 ≤ scale by omega) (show 0 ≤ 17320 - 3 * scale by omega)
    have hscaled := Int.mul_le_mul_of_nonneg_left hcharge' (show 0 ≤ scale by omega)
    have hcomm : scale * (n * missed) = n * (scale * missed) := by grind
    by_cases hgoal : scale * missed ≤ allowance - 3 * n
    · omega
    · have hstrict := Int.mul_lt_mul_of_pos_left
        (show allowance - 3 * n < scale * missed by omega) (show 0 < n by omega)
      omega

/-- In the small, zero-rich range, integrality increases the pivot rebate from three to four. -/
theorem pivot_missing_zero (n r missed : Int) (hn : 5682 ≤ n) (hnMax : n < 5689)
    (hmissed : 0 ≤ missed) (hcharge : n * missed ≤ (2890 - 114 * r) * n - 17320) :
    5682 * missed ≤ (2886 - 114 * r) * n := by
  have hbound : missed ≤ 2886 - 114 * r := by
    by_cases h : missed ≤ 2886 - 114 * r
    · exact h
    · have hscaled := Int.mul_le_mul_of_nonneg_left
        (show 2887 - 114 * r ≤ missed by omega) (show 0 ≤ n by omega)
      have heq : n * (2887 - 114 * r) = (2890 - 114 * r) * n - 3 * n := by grind
      omega
  have h0 := Int.mul_le_mul_of_nonneg_right hn hmissed
  have h1 := Int.mul_le_mul_of_nonneg_left hbound (show 0 ≤ n by omega)
  rw [Int.mul_comm n (2886 - 114 * r)] at h1
  omega

/-- A pivot with low pair charge gives a sufficiently large component directly. -/
theorem low_pair_charge_cover (n richPoints r partners lines components covered largest : Int)
    (hn : 5666 ≤ n) (hpoints : 12 * richPoints ≤ 5 * n)
    (hpartners : r ≤ partners) (hscore : 18 * r + partners ≤ 284)
    (hdegree : lines + 2 * components ≤ 3 * r) (htr : components ≤ r)
    (ht : 0 ≤ components) (hcovered : n - richPoints - partners - 4 * lines ≤ covered)
    (hsum : covered ≤ components * largest) :
    n - richPoints - 88 ≤ 14 * largest := by
  let available := n - richPoints
  have htmax : components ≤ 14 := by omega
  have hremaining : available - 284 + 14 * components ≤ covered := by dsimp [available]; omega
  have htpos : 0 < components := by
    by_cases hp : 0 < components
    · exact hp
    · have heq : components = 0 := by omega
      simp [heq] at hsum
      dsimp [available] at hremaining
      omega
  have hprod := Int.mul_nonneg (show 0 ≤ 14 - components by omega)
    (show 0 ≤ available - 284 by dsimp [available]; omega)
  have heq : 14 * (available - 284 + 14 * components) - components * (available - 88) =
      (14 - components) * (available - 284) := by grind
  by_cases h : available - 88 ≤ 14 * largest
  · exact h
  · have hlt := Int.mul_lt_mul_of_pos_left (show 14 * largest < available - 88 by omega) htpos
    have hcomm : components * (14 * largest) = 14 * (components * largest) := by grind
    omega

/-- Removing the line components costs at most the charge minus 32 per remaining component. -/
theorem low_charge_cover (n richPoints r partners lines components covered cap : Int)
    (hscore : 36 * r + partners ≤ cap)
    (hdegree : lines + 2 * components ≤ 3 * r) (htr : components ≤ r)
    (hcovered : n - richPoints - partners - 4 * lines ≤ covered) :
    n - richPoints - cap + 32 * components ≤ covered := by omega

/-- The number of eligible points has a useful quadratic lower bound. -/
theorem available_square_lower (n rich richPoints : Int) (hn : 0 ≤ n)
    (hshare : 2 * richPoints ≤ rich) :
    n * (n - rich) ≤ (n - richPoints) * (n - richPoints) := by
  have hmul := Int.mul_le_mul_of_nonneg_left (show n - rich ≤ n - 2 * richPoints by omega) hn
  have hsquare : 0 ≤ richPoints * richPoints := by
    by_cases h : 0 ≤ richPoints
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have heq : (n - richPoints) * (n - richPoints) =
      n * (n - 2 * richPoints) + richPoints * richPoints := by grind
  omega

/-- When each point contributes at least 285, small pairs cover at most 11% of the eligible set. -/
theorem small_pair_size_sum (n rich richPoints unionSize total : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hsmall : 7 * unionSize ≤ n - richPoints) (hintersection : total - 9 ≤ unionSize)
    (hpairs : 5 * (unionSize * (n - richPoints + 285 - unionSize)) ≤ 2930 * n - 2894 * rich) :
    100 * total ≤ 11 * (n - richPoints) + 900 := by
  let available := n - richPoints
  by_cases h : 100 * unionSize < 11 * available
  · dsimp [available] at h
    omega
  · have hprod := Int.mul_nonneg (show 0 ≤ 100 * unionSize - 11 * available by omega)
      (show 0 ≤ 89 * available + 28500 - 100 * unionSize by dsimp [available]; omega)
    have hfactor : 10000 * (unionSize * (n - richPoints + 285 - unionSize)) -
        979 * (available * available) - 313500 * available =
        (100 * unionSize - 11 * available) * (89 * available + 28500 - 100 * unionSize) := by
      dsimp [available]; grind
    have hsquare : n * (n - rich) ≤ available * available :=
      available_square_lower n rich richPoints (by omega) hshare
    have hscale := Int.mul_le_mul_of_nonneg_right (show 5547000 ≤ 979 * n by omega)
      (show 0 ≤ n - rich by omega)
    have hnormal : (979 * n) * (n - rich) = 979 * (n * (n - rich)) := by grind
    dsimp [available] at hprod hfactor hsquare
    omega

theorem large_charge_triple (r partners : Int) (hpartners : r ≤ partners)
    (hcharge : 666 ≤ 36 * r + partners) : 504 ≤ 27 * r + partners := by omega

/-- A sufficiently high charge bounds a union of three small components. -/
theorem small_triple_size_sum (n rich richPoints unionSize total : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hsmall : 14 * unionSize ≤ 3 * (n - richPoints)) (hintersection : total - 27 ≤ unionSize)
    (hpairs : 10 * (unionSize * (n - richPoints + 504 - unionSize)) ≤ 8020 * n - 7921 * rich) :
    1000 * total ≤ 151 * (n - richPoints) + 27000 := by
  let available := n - richPoints
  by_cases h : 1000 * unionSize < 151 * available
  · dsimp [available] at h
    omega
  · have hprod := Int.mul_nonneg (show 0 ≤ 1000 * unionSize - 151 * available by omega)
      (show 0 ≤ 849 * available + 504000 - 1000 * unionSize by dsimp [available]; omega)
    have hfactor : 1000000 * (unionSize * (n - richPoints + 504 - unionSize)) -
        128199 * (available * available) - 76104000 * available =
        (1000 * unionSize - 151 * available) * (849 * available + 504000 - 1000 * unionSize) := by
      dsimp [available]; grind
    have hsquare : n * (n - rich) ≤ available * available :=
      available_square_lower n rich richPoints (by omega) hshare
    have hscale := Int.mul_le_mul_of_nonneg_right (show 726300000 ≤ 128199 * n by omega)
      (show 0 ≤ n - rich by omega)
    have hnormal : (128199 * n) * (n - rich) = 128199 * (n * (n - rich)) := by grind
    dsimp [available] at hprod hfactor hsquare
    omega

/-- The average size is bounded by the average of the largest group. -/
theorem largest_group_cover (covered components top last group scale cap : Int)
    (hgroup : 0 ≤ group) (ht : group ≤ components) (hscale : 0 ≤ scale)
    (horder : group * last ≤ top) (hcap : scale * top ≤ cap)
    (hcovered : covered ≤ top + (components - group) * last) :
    scale * (group * covered) ≤ components * cap := by
  have hgap := Int.mul_nonneg (show 0 ≤ components - group by omega)
    (show 0 ≤ top - group * last by omega)
  have heq : components * top - group * (top + (components - group) * last) =
      (components - group) * (top - group * last) := by grind
  have hcovered' := Int.mul_le_mul_of_nonneg_left hcovered hgroup
  have hx := Int.mul_le_mul_of_nonneg_left (show group * covered ≤ components * top by omega) hscale
  have hy := Int.mul_le_mul_of_nonneg_left hcap (show 0 ≤ components by omega)
  have hnormal : scale * (components * top) = components * (scale * top) := by grind
  omega

/-- The pair-average bound contradicts a low-charge cover with at most seventeen components. -/
theorem low_charge_pair_contradiction (n richPoints components covered : Int) (hn : 5666 ≤ n)
    (hpoints : 12 * richPoints ≤ 5 * n) (ht : components ≤ 17)
    (hcovered : n - richPoints - 665 + 32 * components ≤ covered)
    (hsum : 200 * covered ≤ components * (11 * (n - richPoints) + 900)) : False := by
  let available := n - richPoints
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ 11 * available - 5500 by
    dsimp [available]; omega)
  have heq : components * (11 * available + 900) =
      components * (11 * available - 5500) + 6400 * components := by grind
  change 200 * covered ≤ components * (11 * available + 900) at hsum
  change available - 665 + 32 * components ≤ covered at hcovered
  omega

/-- The triple-average bound contradicts a low-charge cover with at most eighteen components. -/
theorem low_charge_triple_contradiction (n richPoints components covered : Int) (hn : 5666 ≤ n)
    (hpoints : 12 * richPoints ≤ 5 * n) (ht : components ≤ 18)
    (hcovered : n - richPoints - 702 + 32 * components ≤ covered)
    (hsum : 3000 * covered ≤ components * (151 * (n - richPoints) + 27000)) : False := by
  let available := n - richPoints
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ 151 * available - 69000 by
    dsimp [available]; omega)
  have heq : components * (151 * available + 27000) =
      components * (151 * available - 69000) + 96000 * components := by grind
  change 3000 * covered ≤ components * (151 * available + 27000) at hsum
  change available - 702 + 32 * components ≤ covered at hcovered
  omega

theorem charge_triple_for_nineteen (r partners : Int) (hpartners : r ≤ partners)
    (hcharge : 703 ≤ 36 * r + partners) : 532 ≤ 27 * r + partners := by omega

/-- The higher inside charge gives a three-component cap with an additional rich-pair discount. -/
theorem smaller_triple_size_sum (n rich richPoints unionSize total : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hsmall : 14 * unionSize ≤ 3 * (n - richPoints)) (hintersection : total - 26 ≤ unionSize)
    (hpairs : 10 * (unionSize * (n - richPoints + 532 - unionSize)) ≤ 8020 * n - 7921 * rich - 47920) :
    2000 * total ≤ 299 * (n - richPoints) - 10 * rich + 55500 := by
  let available := n - richPoints
  let cut := 299 * available - 10 * rich
  by_cases h : 2000 * unionSize < cut + 3500
  · dsimp [cut, available] at h
    omega
  · let remaining := 2000 * (available + 532) - 2000 * unionSize - cut
    have hremaining : 1250 * available + 1064000 ≤ remaining := by dsimp [remaining, cut, available]; omega
    have hprod := Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hremaining (by decide : 0 ≤ (3500 : Int)))
      (Int.mul_le_mul_of_nonneg_right (show 3500 ≤ 2000 * unionSize - cut by omega)
        (show 0 ≤ remaining by omega))
    have hcredit : 3500 * (1250 * available + 1064000) = 4375000 * available + 3724000000 := by grind
    change 3500 * (1250 * available + 1064000) ≤
      (2000 * unionSize - cut) * (2000 * (available + 532) - 2000 * unionSize - cut) at hprod
    have hfactor : 4000000 * (unionSize * (n - richPoints + 532 - unionSize)) -
        (508599 * (available * available) + 318136000 * available -
          14020 * (available * rich) - 10640000 * rich - 100 * (rich * rich)) =
        (2000 * unionSize - cut) * (2000 * (available + 532) - 2000 * unionSize - cut) := by
      dsimp [cut, available]; grind
    have hmul₁ := Int.mul_le_mul_of_nonneg_right
      (show available ≤ n by dsimp [available]; omega) hrich0
    have hmul₂ := Int.mul_le_mul_of_nonneg_right hrich hrich0
    have hsquare : n * (n - rich) ≤ available * available :=
      available_square_lower n rich richPoints (by omega) hshare
    have hdouble := Int.mul_le_mul_of_nonneg_right
      (show 2 * n - rich ≤ 2 * available by dsimp [available]; omega)
      (show 0 ≤ 2 * n - rich by omega)
    have hdouble' := Int.mul_le_mul_of_nonneg_left
      (show 2 * n - rich ≤ 2 * available by dsimp [available]; omega)
      (show 0 ≤ 2 * available by dsimp [available]; omega)
    have hdecomp : (2 * n - rich) * (2 * n - rich) =
        4 * (n * (n - rich)) + rich * rich := by grind
    have hscaleSq : (2 * available) * (2 * available) = 4 * (available * available) := by grind
    by_cases hx : 2 * rich ≤ n
    · have hcoef : 0 ≤ 508599 * n - 522719 * rich := by omega
      have heq : n * (508599 * n - 522719 * rich) =
          508599 * (n * (n - rich)) - 14120 * (n * rich) := by grind
      dsimp [available] at hprod hcredit hfactor hmul₁ hsquare
      by_cases hn' : 5683 ≤ n
      · have hscale := Int.mul_le_mul_of_nonneg_right hn' hcoef
        omega
      · have hscale := Int.mul_le_mul_of_nonneg_right hn hcoef
        omega
    · have hquad := Int.mul_le_mul_of_nonneg_right (show n ≤ 2 * rich by omega) hrich0
      have hscaled : (2 * rich) * rich = 2 * (rich * rich) := by grind
      have hcoef : 0 ≤ 4068792 * n - 3673153 * rich := by omega
      have heq : n * (4068792 * n - 3673153 * rich) =
          4068792 * (n * (n - rich)) + 395639 * (n * rich) := by grind
      show 2000 * total ≤ 299 * (n - richPoints) - 10 * rich + 55500
      dsimp [available] at hprod hcredit hfactor hmul₁ hdouble hdouble' hscaleSq
      by_cases hn' : 5683 ≤ n
      · have hscale := Int.mul_le_mul_of_nonneg_right hn' hcoef
        omega
      · have hscale := Int.mul_le_mul_of_nonneg_right hn hcoef
        omega

/-- The stronger triple cap uses the actual number of rich points to handle nineteen components. -/
theorem low_charge_nineteen_contradiction (n rich richPoints components covered : Int)
    (hn : 5666 ≤ n) (ht : components ≤ 19) (hrich : rich ≤ n)
    (hpoints : 12 * richPoints ≤ 5 * n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hcovered : n - richPoints - 733 + 32 * components ≤ covered)
    (hsum : 6000 * covered ≤ components * (299 * (n - richPoints) - 10 * rich + 55500)) : False := by
  let available := n - richPoints
  have hbound := Int.mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 299 * available - 10 * rich - 136500 by dsimp [available]; omega)
  have heq : components * (299 * available - 10 * rich + 55500) =
      components * (299 * available - 10 * rich - 136500) + 192000 * components := by grind
  change 6000 * covered ≤ components * (299 * available - 10 * rich + 55500) at hsum
  change available - 733 + 32 * components ≤ covered at hcovered
  have htotal : 6000 * covered ≤
      19 * (299 * available - 10 * rich - 136500) + 192000 * components := by
    rw [heq] at hsum
    exact Int.le_trans hsum (Int.add_le_add_right hbound (192000 * components))
  dsimp [available] at htotal hcovered
  omega

/-- A candidate relative union size gives a quadratic lower bound on its outside pairs. -/
private theorem union_floor (n rich available v a b inside : Int)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (huncovered : 0 ≤ available)
    (havailable : available ≤ n) (ha : a ≤ 5000) (hb : 0 ≤ b)
    (hinside : 0 ≤ inside) (hsize : 10000 * v ≤ 5000 * available)
    (hcut : a * available - b * rich ≤ 10000 * v) :
    a * (10000 - a) * (available * available) + (a * inside * 10000) * available -
      b * (10000 - 2 * a + b) * (n * rich) - (b * inside * 10000) * rich ≤
      100000000 * (v * (available + inside - v)) := by
  let cut := a * available - b * rich
  have ha' := Int.mul_le_mul_of_nonneg_right ha huncovered
  have hb' := Int.mul_nonneg hb hrich0
  have hinside' := Int.mul_nonneg (by decide : 0 ≤ (10000 : Int)) hinside
  have hfactor := Int.mul_nonneg (show 0 ≤ 10000 * v - cut by dsimp [cut]; omega)
    (show 0 ≤ 10000 * (available + inside) - 10000 * v - cut by
      have heq : 10000 * (available + inside) = 10000 * available + 10000 * inside := by grind
      dsimp [cut]
      omega)
  have heq : 100000000 * (v * (available + inside - v)) -
      (a * (10000 - a) * (available * available) + (a * inside * 10000) * available -
        b * (10000 - 2 * a) * (available * rich) - (b * inside * 10000) * rich -
        (b * b) * (rich * rich)) =
      (10000 * v - cut) * (10000 * (available + inside) - 10000 * v - cut) := by
    dsimp [cut]; grind
  have hx := Int.mul_le_mul_of_nonneg_right havailable hrich0
  have hy := Int.mul_le_mul_of_nonneg_right hrich hrich0
  have hcoef : 0 ≤ b * (10000 - 2 * a) := by
    exact Int.mul_nonneg hb (by omega)
  have hcross := Int.mul_le_mul_of_nonneg_left hx hcoef
  have hcross' := Int.mul_le_mul_of_nonneg_left hy (Int.mul_nonneg hb hb)
  have hcomb : b * (10000 - 2 * a + b) * (n * rich) =
      b * (10000 - 2 * a) * (n * rich) + (b * b) * (n * rich) := by grind
  omega

/-- The affine bounds for the two rich-share intervals contradict the outside-pair bound. -/
private theorem union_floor_contradiction
    (n rich richPoints product q f g h budget discount scale : Int)
    (hn : scale ≤ n) (hscale0 : 0 ≤ scale) (hn0 : 0 < n) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hq : 0 ≤ q) (hf : 0 ≤ f) (hg : 0 ≤ g) (hcoeff : 8 * g ≤ q)
    (hcold : 10000000 * budget < scale * q + f)
    (hslope : 2 * (scale * (q + g) + h) + f ≤ 20000000 * discount)
    (hfloor : q * ((n - richPoints) * (n - richPoints)) + f * (n - richPoints) -
      g * (n * rich) - h * rich ≤ 100000000 * product)
    (hpairs : 10 * product ≤ budget * n - discount * rich) : False := by
  let available := n - richPoints
  let first := q * n - (q + g) * rich
  have haver := Int.mul_le_mul_of_nonneg_left
    (show 2 * n - rich ≤ 2 * available by dsimp [available]; omega) hf
  have hfn : f * (2 * n - rich) = 2 * (f * n) - f * rich := by grind
  have hf' : f * (2 * available) = 2 * (f * available) := by grind
  change q * (available * available) + f * available - g * (n * rich) - h * rich
    ≤ 100000000 * product at hfloor
  have hlimit : scale * first ≤ q * (available * available) - g * (n * rich) := by
    by_cases hx : 2 * rich ≤ n
    · have hsq : n * (n - rich) ≤ available * available :=
        available_square_lower n rich richPoints (by omega) hshare
      have hsq' := Int.mul_le_mul_of_nonneg_left hsq hq
      have hbase := Int.mul_le_mul_of_nonneg_left (show rich ≤ n - rich by omega) hq
      have hcross := Int.mul_le_mul_of_nonneg_right (show g ≤ q by omega) hrich0
      have hfpos : 0 ≤ first := by
        have heq : first = q * (n - rich) - g * rich := by dsimp [first]; grind
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hn hfpos
      have heq : n * first = q * (n * (n - rich)) - g * (n * rich) := by dsimp [first]; grind
      omega
    · have hdouble := Int.mul_le_mul_of_nonneg_right
        (show 2 * n - rich ≤ 2 * available by dsimp [available]; omega)
        (show 0 ≤ 2 * n - rich by omega)
      have hdouble' := Int.mul_le_mul_of_nonneg_left
        (show 2 * n - rich ≤ 2 * available by dsimp [available]; omega)
        (show 0 ≤ 2 * available by dsimp [available]; omega)
      have hdecomp : (2 * n - rich) * (2 * n - rich) =
          4 * (n * (n - rich)) + rich * rich := by grind
      have hscaleSq : (2 * available) * (2 * available) = 4 * (available * available) := by grind
      have hquad := Int.mul_le_mul_of_nonneg_right (show n ≤ 2 * rich by omega) hrich0
      have hquad' : (2 * rich) * rich = 2 * (rich * rich) := by grind
      have hsq : 8 * (n * (n - rich)) + n * rich ≤ 8 * (available * available) := by omega
      have hsq' := Int.mul_le_mul_of_nonneg_left hsq hq
      let second := 8 * q * n - (7 * q + 8 * g) * rich
      have hqrich := Int.mul_le_mul_of_nonneg_left hrich (show 0 ≤ 7 * q + 8 * g by omega)
      have hcoef := Int.mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ n by omega)
      have hcoef' : (7 * q + 8 * g) * n = 7 * (q * n) + (8 * g) * n := by grind
      have hcoef'' : (8 * g) * n = 8 * (g * n) := by grind
      have hcoefQ : (8 * q) * n = 8 * (q * n) := by grind
      have hsecond : 0 ≤ second := by dsimp [second]; omega
      have hmul := Int.mul_le_mul_of_nonneg_right hn hsecond
      have heq : second * n =
          8 * (q * (n * (n - rich))) + q * (n * rich) - 8 * (g * (n * rich)) := by
        dsimp [second]; grind
      have hshift : second = 8 * first + q * rich := by dsimp [second, first]; grind
      have hsqNorm : q * (8 * (n * (n - rich)) + n * rich) =
          8 * (q * (n * (n - rich))) + q * (n * rich) := by grind
      have hsqNorm' : q * (8 * (available * available)) = 8 * (q * (available * available)) := by grind
      have hfirst : (scale * second) = 8 * (scale * first) + scale * (q * rich) := by rw [hshift]; grind
      have hscaleProduct := Int.mul_nonneg hscale0 (Int.mul_nonneg hq hrich0)
      have hnorm : n * second = second * n := Int.mul_comm _ _
      omega
  have hnumber : scale * first =
      (scale * q) * n - (scale * (q + g)) * rich := by dsimp [first]; grind
  have hcold' := Int.mul_lt_mul_of_pos_right hcold (show 0 < n by omega)
  have hslope' := Int.mul_le_mul_of_nonneg_right hslope hrich0
  have hcoldNorm : (10000000 * budget) * n = 10000000 * (budget * n) := by grind
  have hcoldNorm' : (scale * q + f) * n = (scale * q) * n + f * n := by grind
  have hslopeNorm : (2 * (scale * (q + g) + h) + f) * rich =
      2 * ((scale * (q + g)) * rich) + 2 * (h * rich) + f * rich := by grind
  have hslopeNorm' : (20000000 * discount) * rich = 20000000 * (discount * rich) := by grind
  omega

/-- Given charge 740, the relative union cap for four components pays a larger low-charge cover. -/
theorem four_component_relative (n rich richPoints v : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hsize : 14 * v ≤ 4 * (n - richPoints))
    (hpairs : 10 * (v * (n - richPoints + 734 - v)) ≤ 10180 * n - 10054 * rich - 60880) :
    10000 * v < 1920 * (n - richPoints) - 50 * rich := by
  by_cases h : 10000 * v < 1920 * (n - richPoints) - 50 * rich
  · exact h
  · have hf := union_floor n rich (n - richPoints) v 1920 50 734 hrich0 hrich
      (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
    exfalso
    by_cases hscale : 5682 ≤ n
    · exact union_floor_contradiction n rich richPoints (v * (n - richPoints + 734 - v))
        15513600 14092800000 310500 367000000 10180 10054 5682 hscale (by decide) (by omega) hrich0 hrich hshare
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf (by omega)
    · exact union_floor_contradiction n rich richPoints (v * (n - richPoints + 734 - v))
        15513600 14092800000 310500 367000000 10170 10054 5666 hn (by decide) (by omega) hrich0 hrich hshare
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf (by omega)

/-- Given charge 966, the five-component cap pays for a pivot with twenty-one intervals. -/
theorem five_component_relative (n rich richPoints v : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hsize : 14 * v ≤ 5 * (n - richPoints))
    (hpairs : 10 * (v * (n - richPoints + 966 - v)) ≤ 12340 * n - 12187 * rich - 73840) :
    10000 * v < 2318 * (n - richPoints) - 70 * rich := by
  by_cases h : 10000 * v < 2318 * (n - richPoints) - 70 * rich
  · exact h
  · have hf := union_floor n rich (n - richPoints) v 2318 70 966 hrich0 hrich
      (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
    exfalso
    by_cases hscale : 5682 ≤ n
    · exact union_floor_contradiction n rich richPoints (v * (n - richPoints + 966 - v))
        17806876 22391880000 380380 676200000 12340 12187 5682 hscale (by decide) (by omega) hrich0 hrich hshare
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf (by omega)
    · exact union_floor_contradiction n rich richPoints (v * (n - richPoints + 966 - v))
        17806876 22391880000 380380 676200000 12328 12187 5666 hn (by decide) (by omega) hrich0 hrich hshare
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf (by omega)

theorem low_charge_twenty_contradiction (n rich richPoints components covered : Int)
    (hn : 5666 ≤ n) (ht : components ≤ 20) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hpoints : 12 * richPoints ≤ 5 * n)
    (hcovered : n - richPoints - 965 + 41 * components ≤ covered)
    (hsum : 40000 * covered ≤ components * (1920 * (n - richPoints) - 50 * rich)) : False := by
  let available := n - richPoints
  let cap := 1920 * available - 50 * rich - 1640000
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ cap by dsimp [cap, available]; omega)
  change 40000 * covered ≤ components * (1920 * available - 50 * rich) at hsum
  have heq : components * (1920 * available - 50 * rich) =
      components * cap + 1640000 * components := by dsimp [cap]; grind
  rw [heq] at hsum
  have htotal := Int.le_trans hsum (Int.add_le_add_right hbound (1640000 * components))
  have hlinear : 40000 * covered ≤
      38400 * (n - richPoints) - 1000 * rich - 32800000 + 1640000 * components := by
    dsimp [cap, available] at htotal
    omega
  omega

theorem low_charge_twenty_one_contradiction (n rich richPoints components covered : Int)
    (hn : 5666 ≤ n) (ht : components ≤ 21) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hpoints : 12 * richPoints ≤ 5 * n)
    (hcovered : n - richPoints - 1198 + 50 * components ≤ covered)
    (hsum : 50000 * covered ≤ components * (2318 * (n - richPoints) - 70 * rich)) : False := by
  let available := n - richPoints
  let cap := 2318 * available - 70 * rich - 2500000
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ cap by dsimp [cap, available]; omega)
  change 50000 * covered ≤ components * (2318 * available - 70 * rich) at hsum
  have heq : components * (2318 * available - 70 * rich) =
      components * cap + 2500000 * components := by dsimp [cap]; grind
  rw [heq] at hsum
  have htotal := Int.le_trans hsum (Int.add_le_add_right hbound (2500000 * components))
  have hlinear : 50000 * covered ≤
      48678 * (n - richPoints) - 1470 * rich - 52500000 + 2500000 * components := by
    dsimp [cap, available] at htotal
    omega
  omega

theorem large_charge_five_and_cubic (r partners : Int) (hpartners : r ≤ partners)
    (hcharge : 1199 ≤ 54 * r + partners) :
    1010 ≤ 45 * r + partners ∧ 946 ≤ 42 * r + partners ∧ 220 ≤ 9 * r + partners := by
  by_cases h : r ≤ 21 <;> omega

/-- Five small nonlinear components cannot cover 1299 points together. -/
theorem five_component_union (n rich richPoints unionSize : Int) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hpoints : 12 * richPoints ≤ 5 * n) (hshare : 2 * richPoints ≤ rich)
    (hsize : unionSize ≤ 1900)
    (hpairs : 10 * (unionSize * (n - richPoints + 1010 - unionSize)) ≤
      12340 * n - 12187 * rich - 73840) : unionSize ≤ 1298 := by
  by_cases h : unionSize ≤ 1298
  · exact h
  · have hprod := Int.mul_nonneg (show 0 ≤ unionSize - 1299 by omega)
      (show 0 ≤ n - richPoints + 1010 - unionSize - 1299 by omega)
    have heq : unionSize * (n - richPoints + 1010 - unionSize) -
        1299 * (n - richPoints - 289) =
        (unionSize - 1299) * (n - richPoints + 1010 - unionSize - 1299) := by grind
    omega

/-- Removing the common pivot reduces the total intersection allowance to 84. -/
theorem five_component_size_sum (n rich richPoints total unionSize insideCharge outsideCharge : Int)
    (hn : 5666 ≤ n) (hrich0 : 0 ≤ rich) (hpoints : 12 * richPoints ≤ 5 * n)
    (hshare : 2 * richPoints ≤ rich) (hsize : unionSize ≤ 1900)
    (hintersection : total - 84 ≤ unionSize) (hinside : 1010 * unionSize ≤ insideCharge)
    (htotal : 10 * (insideCharge + outsideCharge) ≤ 12340 * n - 12187 * rich - 73840)
    (hpairs : unionSize * (n - richPoints - unionSize) ≤ outsideCharge) : total ≤ 1382 := by
  have hsplit : unionSize * (n - richPoints + 1010 - unionSize) =
      unionSize * (n - richPoints - unionSize) + 1010 * unionSize := by grind
  have hbound := five_component_union n rich richPoints unionSize hn hrich0 hpoints hshare hsize
    (by rw [hsplit]; omega)
  omega

/-- If one of the five components is a conic, each long strip costs at most 42 partners. -/
theorem five_component_mixed_size_sum (n rich richPoints total unionSize insideCharge outsideCharge : Int)
    (hn : 5666 ≤ n) (hrich0 : 0 ≤ rich) (hpoints : 12 * richPoints ≤ 5 * n)
    (hshare : 2 * richPoints ≤ rich) (hsize : unionSize ≤ 1900)
    (hintersection : total - 90 ≤ unionSize) (hinside : 946 * unionSize ≤ insideCharge)
    (htotal : 5 * (insideCharge + outsideCharge) ≤ 5810 * n - 5738 * rich - 34760)
    (hpairs : unionSize * (n - richPoints - unionSize) ≤ outsideCharge) : total ≤ 1309 := by
  by_cases h : unionSize ≤ 1219
  · omega
  · have hprod := Int.mul_nonneg (show 0 ≤ unionSize - 1220 by omega)
      (show 0 ≤ n - richPoints + 946 - unionSize - 1220 by omega)
    have heq : unionSize * (n - richPoints - unionSize) + 946 * unionSize -
        1220 * (n - richPoints - 274) =
        (unionSize - 1220) * (n - richPoints + 946 - unionSize - 1220) := by grind
    omega

/-- At most 380 points are assigned to each of the four components larger than the fifth. -/
theorem five_component_assignment (covered a b c d fifth i j k l : Int) (hcovered : 1900 ≤ covered)
    (hi : i ≤ 380) (hj : j ≤ 380) (hk : k ≤ 380) (hl : l ≤ 380)
    (ha : fifth ≤ a) (hb : fifth ≤ b) (hc : fifth ≤ c) (hd : fifth ≤ d)
    (hcap : a + b + c + d + fifth ≤ 1382) :
    a * i + b * j + c * k + d * l + fifth * (covered - i - j - k - l) ≤ 276 * covered + 760 := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ a - fifth by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left hj (show 0 ≤ b - fifth by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ c - fifth by omega)
  have h₄ := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ d - fifth by omega)
  have hsum : a * i + b * j + c * k + d * l + fifth * (covered - i - j - k - l) =
      fifth * covered + (a - fifth) * i + (b - fifth) * j + (c - fifth) * k + (d - fifth) * l := by grind
  rw [Int.mul_comm (a - fifth) 380] at h₁
  rw [Int.mul_comm (b - fifth) 380] at h₂
  rw [Int.mul_comm (c - fifth) 380] at h₃
  rw [Int.mul_comm (d - fifth) 380] at h₄
  have htail := Int.mul_le_mul_of_nonneg_left hcovered (show 0 ≤ 276 - fifth by omega)
  rw [Int.mul_comm (276 - fifth) 1900] at htail
  have hsplit : (276 - fifth) * covered = 276 * covered - fifth * covered := by grind
  omega

/-- Assigning each point once bounds its contribution by the size of one component. -/
theorem assigned_pair_bound (choices : List Nat) (a : Nat)
    (hchoices : ∀ count ∈ choices, count ≤ a) :
    choices.sum ≤ a * choices.length := by
  induction choices with
  | nil => simp
  | cons count rest ih =>
    have hhead := hchoices count (by simp)
    have htail := ih (fun c hc => hchoices c (by simp [hc]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- The square-root contribution of rich components can be charged linearly. -/
theorem rich_line_load (lines rich excess : Int) (hlines : 0 ≤ lines) (hrich : 0 ≤ rich)
    (hsquare : excess * excess ≤ 2 * (lines * rich)) :
    2 * excess ≤ 2 * lines + rich := by
  let cap := 2 * lines + rich
  by_cases h : 2 * excess ≤ cap
  · exact h
  · have hcap : 0 ≤ cap := by dsimp [cap]; omega
    have hlt : cap < 2 * excess := by omega
    have hs := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) hcap
    have ht := Int.mul_lt_mul_of_pos_left hlt (show 0 < 2 * excess by omega)
    have hsquareCap : cap * cap = (2 * lines - rich) * (2 * lines - rich) +
        8 * (lines * rich) := by dsimp [cap]; grind
    have hscale : (2 * excess) * (2 * excess) = 4 * (excess * excess) := by grind
    have hnonneg : 0 ≤ (2 * lines - rich) * (2 * lines - rich) := by
      by_cases hh : 0 ≤ 2 * lines - rich
      · exact Int.mul_nonneg hh hh
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

/-- The doubled point counts retain the half-integer term from the rich-pair share. -/
theorem cover_pair_loss (n twiceP left right lines short conic : Int)
    (hp0 : 0 ≤ twiceP) (hp : twiceP ≤ 2 * n) (hl0 : 276 ≤ left) (hl : left ≤ n)
    (hshort : 0 ≤ short) (hconic : conic ≤ lines) (hlines : 0 ≤ lines)
    (hleft : twiceP - 16 * short - 8 * (lines - conic) ≤ 2 * left)
    (hright : twiceP - 16 * short - 10 * lines ≤ 2 * right) :
    twiceP * (twiceP - 552) - 4 * (n * (16 * short + 9 * lines - 4 * conic) - 1380 * lines)
      ≤ 4 * ((left - 276) * right) := by
  have hS := Int.mul_le_mul_of_nonneg_right
    (show twiceP - 2 * left ≤ 16 * short + 8 * (lines - conic) by omega) hp0
  have hT := Int.mul_le_mul_of_nonneg_left
    (show twiceP - 2 * right ≤ 16 * short + 10 * lines by omega)
    (show 0 ≤ 2 * (left - 276) by omega)
  have hS' := Int.mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 16 * short + 8 * (lines - conic) by omega)
  have hT' := Int.mul_le_mul_of_nonneg_right (show 2 * (left - 276) ≤ 2 * (n - 276) by omega)
    (show 0 ≤ 16 * short + 10 * lines by omega)
  have hsplit : twiceP * (twiceP - 552) - 4 * ((left - 276) * right) =
      (twiceP - 2 * left) * twiceP + (2 * (left - 276)) * (twiceP - 2 * right) := by grind
  have htotal : (16 * short + 8 * (lines - conic)) * (2 * n) +
      (2 * (n - 276)) * (16 * short + 10 * lines) =
      4 * (n * (16 * short + 9 * lines - 4 * conic) - 1380 * lines) - 8832 * short := by grind
  omega

def coverBlockCost (n rich lines short : Int) (hasConic : Bool) : Int :=
  let intervals := 240 * n - 237 * rich - 1440
  (90 * n - 3 * intervals) * lines + (160 * n - 9 * intervals) * short -
    (if hasConic then 40 * n else 3 * intervals) - 13800 * lines

/-- Dropped short blocks reduce degree, and a conic factor guarantees a rich line. -/
theorem long_block_budget (n rich lines short r : Int) (hasConic : Bool) (hn : 5666 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hl : 0 ≤ lines) (hs : 0 ≤ short)
    (hconic : hasConic = true → 1 ≤ lines) (hdegree : lines + 3 * short ≤ 3 * r) :
    coverBlockCost n rich lines short hasConic ≤
      -669 * (n - rich) + (270 * r + 10) * rich - 13800 := by
  have hlow : coverBlockCost n 0 lines short hasConic ≤ -669 * n - 13800 := by
    have hline := Int.mul_le_mul_of_nonneg_right
      (show 90 * n - 3 * (240 * n - 1440) ≤ -629 * n by omega) hl
    have hshort := Int.mul_nonpos_of_nonpos_of_nonneg
      (show 160 * n - 9 * (240 * n - 1440) ≤ 0 by omega) hs
    cases hasConic with
    | false =>
      have hline' := Int.mul_nonpos_of_nonpos_of_nonneg (show -629 * n ≤ 0 by omega) hl
      dsimp [coverBlockCost]
      simp only [Int.sub_zero]
      omega
    | true =>
      have hline' := Int.mul_le_mul_of_nonneg_left (hconic rfl)
        (show 0 ≤ 629 * n + 13800 by omega)
      have heq : (629 * n + 13800) * lines = -((-629 * n) * lines) + 13800 * lines := by grind
      dsimp [coverBlockCost]
      simp only [Int.sub_zero]
      omega
  have hhigh : coverBlockCost n n lines short hasConic ≤ (270 * r + 10) * n - 13800 := by
    have hbound := Int.mul_le_mul_of_nonneg_right (show 90 * lines + 160 * short ≤ 270 * r by omega)
      (show 0 ≤ n by omega)
    have hprod := Int.mul_nonneg (show 0 ≤ 3 * n - 1440 by omega)
      (show 0 ≤ 3 * lines + 9 * short by omega)
    have heq : (90 * n - 3 * (240 * n - 237 * n - 1440)) * lines +
        (160 * n - 9 * (240 * n - 237 * n - 1440)) * short =
        (90 * lines + 160 * short) * n - (3 * n - 1440) * (3 * lines + 9 * short) := by grind
    have hcharge : (270 * r + 10) * n = (270 * r) * n + 10 * n := by grind
    have hintervals : 240 * n - 237 * n - 1440 = 3 * n - 1440 := by omega
    cases hasConic <;> dsimp [coverBlockCost] <;> omega
  have hS := Int.mul_le_mul_of_nonneg_left hlow (show 0 ≤ n - rich by omega)
  have hT := Int.mul_le_mul_of_nonneg_left hhigh hrich0
  have hsplit : n * coverBlockCost n rich lines short hasConic =
      (n - rich) * coverBlockCost n 0 lines short hasConic +
        rich * coverBlockCost n n lines short hasConic := by
    cases hasConic <;> dsimp [coverBlockCost] <;> grind
  have htarget : (n - rich) * (-669 * n - 13800) + rich * ((270 * r + 10) * n - 13800) =
      n * (-669 * (n - rich) + (270 * r + 10) * rich - 13800) := by grind
  by_cases h : coverBlockCost n rich lines short hasConic ≤ -669 * (n - rich) + (270 * r + 10) * rich - 13800
  · exact h
  · have hlt := Int.mul_lt_mul_of_pos_left (Int.not_le.mp h) (show 0 < n by omega)
    omega

/-- At zero rich share a long-strip cover has no conic, giving the stronger cubic rebate. -/
theorem zero_rich_block_budget (n lines short : Int) (hn : 5666 ≤ n)
    (hl : 0 ≤ lines) (hs : 0 ≤ short) :
    coverBlockCost n 0 lines short false ≤ -716 * n - 13800 := by
  have hline := Int.mul_nonpos_of_nonpos_of_nonneg
    (show 90 * n - 3 * (240 * n - 1440) ≤ 0 by omega) hl
  have hshort := Int.mul_nonpos_of_nonpos_of_nonneg
    (show 160 * n - 9 * (240 * n - 1440) ≤ 0 by omega) hs
  simp [coverBlockCost]
  omega

/-- A small cover retains enough points for pigeonholing into at most five components. -/
theorem small_cover_load (r : Int) (hr : 0 ≤ r) :
    2887 - 114 * r + 4 * (3 * r) + 287 ≤ 3174 := by omega

theorem small_cover_pigeonhole (covered largest : Int)
    (hcovered : 2507 ≤ covered) (hsum : covered ≤ 5 * largest) :
    381 ≤ largest := by omega

def coverCharge (r rich n : Int) : Int :=
  (240 * n - 237 * rich) * (9 * r - 8) + 2020 * n - 1996 * rich -
    669 * (n - rich) + (270 * r + 10) * rich

def coverRebate (r : Int) : Int :=
  1296 * r + 660

/-- The component count and the long-block budget imply the final product bound. -/
theorem long_cover_product_upper (n rich twiceP left right lines short r : Int)
    (hasConic : Bool) (bonus : Int) (hn : 5666 ≤ n) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n)
    (hl : 0 ≤ lines) (hs : 0 ≤ short) (hconic : hasConic = true → 1 ≤ lines)
    (hdegree : lines + 3 * short ≤ 3 * r)
    (hp0 : 0 ≤ twiceP) (hp : twiceP ≤ 2 * n) (hl0 : 276 ≤ left) (hleft : left ≤ n)
    (hS : twiceP - 16 * short - 8 * (lines - (if hasConic then 1 else 0)) ≤ 2 * left)
    (hT : twiceP - 16 * short - 10 * lines ≤ 2 * right)
    (hcount : 10 * ((left - 276) * right) ≤
      (9 * (r - short) - 8 - 3 * (lines + (if hasConic then 0 else 1))) *
        (240 * n - 237 * rich - 1440) + 2020 * n - 1996 * rich - 11920 + 7600)
    (hbonus : bonus = 0 ∨ (bonus = 47 ∧ rich = 0 ∧ hasConic = false)) :
    5 * (twiceP * (twiceP - 552)) ≤ 2 * (coverCharge r rich n - bonus * n) - 20 * coverRebate r := by
  let conic : Int := if hasConic then 1 else 0
  let loss := n * (16 * short + 9 * lines - 4 * conic) - 1380 * lines
  let count := (9 * (r - short) - 8 - 3 * (lines + (if hasConic then 0 else 1))) *
    (240 * n - 237 * rich - 1440) + 2020 * n - 1996 * rich - 11920 + 7600
  have hcl : conic ≤ lines := by cases hasConic <;> simp [conic, hl, hconic]
  have hgap := cover_pair_loss n twiceP left right lines short conic hp0 hp hl0 hleft hs hcl hl hS hT
  change twiceP * (twiceP - 552) - 4 * loss ≤ 4 * ((left - 276) * right) at hgap
  change 10 * ((left - 276) * right) ≤ count at hcount
  have hbudget : coverBlockCost n rich lines short hasConic ≤
      -669 * (n - rich) + (270 * r + 10) * rich - 13800 - bonus * n := by
    rcases hbonus with hb | ⟨hb, hx, hc⟩
    · simpa [hb] using long_block_budget n rich lines short r hasConic hn hrich0 hrich hl hs hconic hdegree
    · rw [hb, hx, hc]
      have hz := zero_rich_block_budget n lines short hn hl hs
      simp only [Int.sub_zero, Int.mul_zero, Int.add_zero]
      omega
  have heq : count + 10 * loss =
      coverCharge r rich n - 10 * coverRebate r + coverBlockCost n rich lines short hasConic -
      (-669 * (n - rich) + (270 * r + 10) * rich - 13800) := by
    cases hasConic <;> dsimp [count, loss, conic, coverCharge, coverRebate, coverBlockCost] <;> grind
  omega

private theorem integer_quadratic_positive (constant linear quadratic delta : Int)
    (hd : -1 ≤ delta) (hc : 0 < constant)
    (hl : 0 ≤ linear + quadratic) (hq : 0 ≤ quadratic) (hm : 0 < constant - linear + quadratic) :
    0 < constant + linear * delta + quadratic * (delta * delta) := by
  by_cases h : 0 ≤ delta
  · by_cases hz : delta = 0
    · simpa [hz] using hc
    · have hp := Int.mul_nonneg h (show 0 ≤ delta - 1 by omega)
      have hq' := Int.mul_nonneg hq hp
      have hl' := Int.mul_nonneg hl h
      have heq : constant + linear * delta + quadratic * (delta * delta) =
          constant + (linear + quadratic) * delta + quadratic * (delta * (delta - 1)) := by grind
      omega
  · have heq : delta = -1 := by omega
    simpa [heq, Int.sub_eq_add_neg] using hm

/-- The rich endpoint is positive for both choices of the cover scale. -/
theorem rich_cover_endpoint (r scale slope : Int) (hr : 6 ≤ r) (hrMax : r ≤ 25)
    (hs : 5682 ≤ scale) (hsMax : scale ≤ 5689) (hc : 0 ≤ slope) (hcMax : slope ≤ 294) :
    let base := scale - 2887 + 114 * r
    0 < 10 * (base * (base - 276) - slope * (2 * base - 276)) -
      scale * coverCharge r 1 1 + 10 * coverRebate r := by
  dsimp only
  let base := scale - 2887 + 114 * r
  have hleft : 3180 ≤ base - slope := by dsimp [base]; omega
  have hright : 2900 ≤ base - 276 - slope := by dsimp [base]; omega
  have hprod := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right hleft (by omega : 0 ≤ (2900 : Int)))
    (Int.mul_le_mul_of_nonneg_left hright (show 0 ≤ base - slope by omega))
  have hsquare := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right hcMax hc)
    (Int.mul_le_mul_of_nonneg_left hcMax (by omega : 0 ≤ (294 : Int)))
  have heq : base * (base - 276) - slope * (2 * base - 276) =
      (base - slope) * (base - 276 - slope) - slope * slope := by grind
  have hcharge : 0 ≤ coverCharge r 1 1 ∧ coverCharge r 1 1 ≤ 7440 := by dsimp [coverCharge]; omega
  have hscaled := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right hsMax hcharge.1)
    (Int.mul_le_mul_of_nonneg_left hcharge.2 (by omega : 0 ≤ (5689 : Int)))
  have hrebate : 0 ≤ coverRebate r := by dsimp [coverRebate]; omega
  change 0 < 10 * (base * (base - 276) - slope * (2 * base - 276)) -
      scale * coverCharge r 1 1 + 10 * coverRebate r
  omega

private theorem cover_affine (r scale base slope n rich : Int) :
    10 * (n * (base * (base - 276)) - (slope * (2 * base - 276)) * rich) -
      scale * coverCharge r rich n + 10 * (n * coverRebate r) =
      (n - rich) * (10 * (base * (base - 276)) - scale * coverCharge r 0 1 + 10 * coverRebate r) +
      rich * (10 * (base * (base - 276) - slope * (2 * base - 276)) -
        scale * coverCharge r 1 1 + 10 * coverRebate r) := by
  dsimp [coverCharge, coverRebate]
  grind

theorem large_cover_positivity (r n rich : Int) (hr : 6 ≤ r) (hrMax : r ≤ 25)
    (hn : 5689 ≤ n) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) :
    let base := 2802 + 114 * r
    0 < 10 * (n * (base * (base - 276)) - (291 * (2 * base - 276)) * rich) -
      5689 * coverCharge r rich n + 10 * (n * coverRebate r) := by
  let base := 2802 + 114 * r
  let low := 10 * (base * (base - 276)) - 5689 * coverCharge r 0 1 + 10 * coverRebate r
  let high := 10 * (base * (base - 276) - 291 * (2 * base - 276)) -
    5689 * coverCharge r 1 1 + 10 * coverRebate r
  let delta := 24 - r
  have heq : low = 46481 + (-36720) * delta + 129960 * (delta * delta) := by
    dsimp [low, base, delta, coverCharge, coverRebate]; grind
  have hlow : 0 < low := by
    rw [heq]
    exact integer_quadratic_positive 46481 (-36720) 129960 delta (by dsimp [delta]; omega)
      (by decide) (by decide) (by decide) (by decide)
  have hhigh : 0 < high := rich_cover_endpoint r 5689 291 hr hrMax
    (by decide) (by decide) (by decide) (by decide)
  have h := affine_from_endpoints low high 1 rich n hrich0 hrich (by omega) (by omega)
  change 0 < 10 * (n * (base * (base - 276)) - (291 * (2 * base - 276)) * rich) -
      5689 * coverCharge r rich n + 10 * (n * coverRebate r)
  rw [cover_affine]
  change 0 < (n - rich) * low + rich * high
  omega

theorem small_zero_cover_positivity (r n : Int) (hrMax : r ≤ 25) (hn : 5682 ≤ n) :
    let base := 2796 + 114 * r
    0 < 10 * (n * (base * (base - 276))) - 5682 * (coverCharge r 0 n - 47 * n) +
      10 * (n * coverRebate r) := by
  let base := 2796 + 114 * r
  let low := 10 * (base * (base - 276)) - 5682 * (coverCharge r 0 1 - 47) + 10 * coverRebate r
  let delta := 24 - r
  have heq : low = 24792 + (-38160) * delta + 129960 * (delta * delta) := by
    dsimp [low, base, delta, coverCharge, coverRebate]; grind
  have hlow : 0 < low := by
    rw [heq]
    exact integer_quadratic_positive 24792 (-38160) 129960 delta (by dsimp [delta]; omega)
      (by decide) (by decide) (by decide) (by decide)
  have hnormal : 10 * (n * (base * (base - 276))) - 5682 * (coverCharge r 0 n - 47 * n) +
      10 * (n * coverRebate r) = n * low := by
    dsimp [low, coverCharge, coverRebate]; grind
  change 0 < 10 * (n * (base * (base - 276))) - 5682 * (coverCharge r 0 n - 47 * n) +
    10 * (n * coverRebate r)
  rw [hnormal]
  exact Int.mul_pos (by omega) hlow

theorem small_rich_cover_positivity (r n rich : Int) (hr : 6 ≤ r) (hrMax : r ≤ 25)
    (hn : 5682 ≤ n) (hnMax : n < 5689) (hrich0 : 10 ≤ rich) (hrich : rich ≤ n) :
    let base := 2795 + 114 * r
    0 < 10 * (n * (base * (base - 276)) - (287 * (2 * base - 276)) * rich) -
      5682 * coverCharge r rich n + 10 * (n * coverRebate r) := by
  let base := 2795 + 114 * r
  let low := 10 * (base * (base - 276)) - 5682 * coverCharge r 0 1 + 10 * coverRebate r
  let high := 10 * (base * (base - 276) - 287 * (2 * base - 276)) -
    5682 * coverCharge r 1 1 + 10 * coverRebate r
  let mixed := 5679 * low + 10 * high
  let delta := 24 - r
  have heq : mixed = 206177912 + (-303433380) * delta + 739342440 * (delta * delta) := by
    dsimp [mixed, low, high, base, delta, coverCharge, coverRebate]; grind
  have hmixed : 0 < mixed := by
    rw [heq]
    exact integer_quadratic_positive 206177912 (-303433380) 739342440 delta (by dsimp [delta]; omega)
      (by decide) (by decide) (by decide) (by decide)
  have hhigh : 0 < high := rich_cover_endpoint r 5682 287 hr hrMax
    (by decide) (by decide) (by decide) (by decide)
  have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ mixed by omega)
    (show 0 ≤ n - rich by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ high by omega)
    (show 0 ≤ 5689 * rich - 10 * n by omega)
  have hnormal : (n - rich) * mixed + (5689 * rich - 10 * n) * high =
      5679 * ((n - rich) * low + rich * high) := by dsimp [mixed]; grind
  change 0 < 10 * (n * (base * (base - 276)) - (287 * (2 * base - 276)) * rich) -
    5682 * coverCharge r rich n + 10 * (n * coverRebate r)
  rw [cover_affine]
  change 0 < (n - rich) * low + rich * high
  omega

/-- Transfer a positive affine endpoint estimate at the chosen scale to the actual cover. -/
theorem cover_product_transfer (n rich scale base slope charge rebate twiceCovered : Int)
    (hn : scale ≤ n) (hs : 5682 ≤ scale) (hsMax : scale ≤ 5689)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hc : 0 ≤ slope) (hb : 3190 + slope ≤ base)
    (hk : 0 ≤ rebate ∧ rebate ≤ 33060)
    (hcovered : 2 * (base * n - slope * rich) ≤ scale * twiceCovered)
    (hupper : 5 * (twiceCovered * (twiceCovered - 552)) ≤ 2 * charge - 20 * rebate)
    (hpos : 0 < 10 * (n * (base * (base - 276)) - (slope * (2 * base - 276)) * rich) -
      scale * charge + 10 * (n * rebate)) : False := by
  let lower := base * n - slope * rich
  let affine := n * (base * (base - 276)) - (slope * (2 * base - 276)) * rich
  change 2 * lower ≤ scale * twiceCovered at hcovered
  change 0 < 10 * affine - scale * charge + 10 * (n * rebate) at hpos
  have hn0 : 0 ≤ n := by omega
  have hscale0 : 0 ≤ scale := by omega
  have hbase := Int.mul_le_mul_of_nonneg_right hb hn0
  have hrichN := Int.mul_le_mul_of_nonneg_left hrich hc
  have hdecomp : (3190 + slope) * n = 3190 * n + slope * n := by grind
  have hlower : 3190 * n ≤ lower := by dsimp [lower]; omega
  have ht : 0 ≤ twiceCovered := by
    by_cases h : 0 ≤ twiceCovered
    · exact h
    · have hle := Int.mul_nonpos_of_nonneg_of_nonpos hscale0 (show twiceCovered ≤ 0 by omega)
      omega
  have ht' := Int.mul_le_mul_of_nonneg_right hsMax ht
  have htN : n ≤ twiceCovered := by omega
  have hsquare := Int.mul_nonneg (Int.mul_nonneg hc hc) (Int.mul_nonneg hrich0 hrich0)
  have hsplit : lower * (lower - 276 * n) = n * affine + (slope * slope) * (rich * rich) := by
    dsimp [lower, affine]; grind
  have hminorant : n * affine ≤ lower * (lower - 276 * n) := by omega
  have hshift : scale * (twiceCovered - 552) = scale * twiceCovered - 552 * scale := by grind
  have hmulLeft := Int.mul_le_mul_of_nonneg_right hcovered
    (show 0 ≤ 2 * (lower - 276 * n) by omega)
  have hmulRight := Int.mul_le_mul_of_nonneg_left
    (show 2 * (lower - 276 * n) ≤ scale * (twiceCovered - 552) by omega)
    (Int.mul_nonneg hscale0 ht)
  have hproduct : 4 * (lower * (lower - 276 * n)) ≤
      (scale * scale) * (twiceCovered * (twiceCovered - 552)) := by
    have hleft : 2 * lower * (2 * (lower - 276 * n)) =
        4 * (lower * (lower - 276 * n)) := by grind
    have hright : (scale * twiceCovered) * (scale * (twiceCovered - 552)) =
        (scale * scale) * (twiceCovered * (twiceCovered - 552)) := by grind
    omega
  have hupper' := Int.mul_le_mul_of_nonneg_left hupper (Int.mul_nonneg hscale0 hscale0)
  have hupperEq : (scale * scale) * (5 * (twiceCovered * (twiceCovered - 552))) =
      5 * ((scale * scale) * (twiceCovered * (twiceCovered - 552))) := by grind
  have hupperNorm : (scale * scale) * (2 * charge - 20 * rebate) =
      2 * ((scale * scale) * charge) - 20 * ((scale * scale) * rebate) := by grind
  have hcharge : 1000 * n ≤ charge := by
    have hprod := Int.mul_le_mul_of_nonneg_left (show 5100 ≤ twiceCovered - 552 by omega) ht
    rw [Int.mul_comm twiceCovered 5100] at hprod
    omega
  have hchargeScale := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ charge by omega)
  have hrebateScale := Int.mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ n + scale by omega)
  rw [Int.mul_comm (n + scale) 33060] at hrebateScale
  have hfactor := Int.mul_nonneg (show 0 ≤ n - scale by omega)
    (show 0 ≤ scale * charge - 10 * ((n + scale) * rebate) by omega)
  have hnormalRebate : (n - scale) * (scale * charge - 10 * ((n + scale) * rebate)) =
      scale * (n * charge) - (scale * scale) * charge -
        10 * (n * (n * rebate)) + 10 * ((scale * scale) * rebate) := by grind
  have hpositive := Int.mul_lt_mul_of_pos_left hpos (show 0 < n by omega)
  have hnormal : n * (10 * affine - scale * charge + 10 * (n * rebate)) =
      10 * (n * affine) - scale * (n * charge) + 10 * (n * (n * rebate)) := by grind
  omega

/-- The three cover cases share the same cleared product transfer. -/
theorem cover_product_contradiction (r rich n twiceCovered : Int) (hn : 5682 ≤ n)
    (hr : 6 ≤ r) (hrMax : r ≤ 25) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n)
    (hrichSize : rich = 0 ∨ 10 ≤ rich)
    (hlarge : 5689 ≤ n → 2 * ((2802 + 114 * r) * n - 291 * rich) ≤ 5689 * twiceCovered)
    (hzero : n < 5689 → rich = 0 → 2 * ((2796 + 114 * r) * n) ≤ 5682 * twiceCovered)
    (hsmall : n < 5689 → 10 ≤ rich → 2 * ((2795 + 114 * r) * n - 287 * rich) ≤ 5682 * twiceCovered)
    (hupper : 5 * (twiceCovered * (twiceCovered - 552)) ≤
      2 * coverCharge r rich n - 20 * coverRebate r)
    (hupperZero : n < 5689 → rich = 0 → 5 * (twiceCovered * (twiceCovered - 552)) ≤
      2 * (coverCharge r rich n - 47 * n) - 20 * coverRebate r) : False := by
  have hk : 0 ≤ coverRebate r ∧ coverRebate r ≤ 33060 := by dsimp [coverRebate]; omega
  by_cases h : 5689 ≤ n
  · exact cover_product_transfer n rich 5689 (2802 + 114 * r) 291
      (coverCharge r rich n) (coverRebate r) twiceCovered h (by decide) (by decide)
      hrich0 hrich (by decide) (by omega) hk (hlarge h) hupper
      (large_cover_positivity r n rich hr hrMax h hrich0 hrich)
  · rcases hrichSize with hx | hx
    · have hupper' := hupperZero (by omega) hx
      subst rich
      exact cover_product_transfer n 0 5682 (2796 + 114 * r) 0
        (coverCharge r 0 n - 47 * n) (coverRebate r) twiceCovered hn (by decide) (by decide)
        (by omega) (by omega) (by decide) (by omega) hk (by simpa using hzero (by omega) rfl)
        hupper' (by simpa using small_zero_cover_positivity r n hrMax hn)
    · exact cover_product_transfer n rich 5682 (2795 + 114 * r) 287
        (coverCharge r rich n) (coverRebate r) twiceCovered hn (by decide) (by decide)
        hrich0 hrich (by decide) (by omega) hk (hsmall (by omega) hx) hupper
        (small_rich_cover_positivity r n rich hr hrMax hn (by omega) hx hrich)

/-- The repeated pivot and the degree slack combine on a block containing the pivot. -/
theorem common_pivot_block_saving (r short lines degree cubics throughPoint innerDegree base : Int)
    (hcap : degree ≤ 3 * (r - short) - lines)
    (hcubic : degree ≤ 2 * (r - short) + cubics)
    (hbase : base ≤ 3) (hinner : base ≤ innerDegree)
    (hthrough : 3 * throughPoint ≤ innerDegree) :
    r - short - lines - 2 ≤
      3 * (3 * (r - short) - lines - degree) + 3 * (innerDegree - base) +
        max 0 (cubics - throughPoint - 1) := by
  omega

/-- Extra line factors or short blocks pay the full common-pivot allowance at zero share. -/
theorem common_pivot_cold_budget (n lines short : Int) (hasConic : Bool)
    (hn : 5666 ≤ n) (hl : 0 ≤ lines) (hs : 0 ≤ short)
    (hconic : hasConic = true → 1 ≤ lines)
    (hextra : 1 ≤ short ∨ (if hasConic then 2 else 1) ≤ lines) :
    coverBlockCost n 0 lines short hasConic ≤
      -(if hasConic then 669 else 716) * n - 13800 - 220 * n := by
  have hline := Int.mul_le_mul_of_nonneg_right
    (show 90 * n - 3 * (240 * n - 1440) ≤ -629 * n by omega) hl
  have hshort := Int.mul_le_mul_of_nonneg_right
    (show 160 * n - 9 * (240 * n - 1440) ≤ -1990 * n by omega) hs
  have hlines : 0 ≤ 629 * (n * lines) := by
    have hprod := Int.mul_nonneg (show 0 ≤ n by omega) hl
    omega
  have hshorts : 0 ≤ 1990 * (n * short) := by
    have hprod := Int.mul_nonneg (show 0 ≤ n by omega) hs
    omega
  have hn1 : (-629 * n) * lines = -629 * (n * lines) := by grind
  have hn2 : (-1990 * n) * short = -1990 * (n * short) := by grind
  cases hasConic
  · simp only [Bool.false_eq_true, ↓reduceIte] at hextra
    dsimp [coverBlockCost]
    simp only [Int.sub_zero]
    rcases hextra with hj | hL
    · have hprod := Int.mul_le_mul_of_nonneg_left hj (show 0 ≤ n by omega)
      simp only [Int.mul_one] at hprod
      omega
    · have hprod := Int.mul_le_mul_of_nonneg_left hL (show 0 ≤ n by omega)
      simp only [Int.mul_one] at hprod
      omega
  · have hL := hconic rfl
    have hprodL := Int.mul_le_mul_of_nonneg_left hL (show 0 ≤ n by omega)
    simp only [Int.mul_one] at hprodL
    simp only [ite_true] at hextra
    dsimp [coverBlockCost]
    simp only [Int.sub_zero]
    rcases hextra with hj | hL'
    · have hprod := Int.mul_le_mul_of_nonneg_left hj (show 0 ≤ n by omega)
      simp only [Int.mul_one] at hprod
      omega
    · have hprod := Int.mul_le_mul_of_nonneg_left hL' (show 0 ≤ n by omega)
      have hnorm : n * 2 = 2 * n := by grind
      omega

theorem common_pivot_saving_cap (n r incoming : Int) (hn : 0 ≤ n)
    (hr : 6 ≤ r) (hrMax : r ≤ 25) (hin : 0 ≤ incoming) :
    (r - 3) * (n - 2888 + 114 * r - incoming - 5) ≤ 22 * n := by
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (show n - 2888 + 114 * r - incoming - 5 ≤ n by omega)
      (show 0 ≤ r - 3 by omega))
    (Int.mul_le_mul_of_nonneg_right (show r - 3 ≤ 22 by omega) hn)

/-- Keep the incoming misses in the pivot bound before applying the cover estimate. -/
theorem window_pivot_charge (n rich r partners incoming : Int)
    (hn : 5666 ≤ n) (hnMax : n < 5682) (hX : 0 ≤ rich) (hpartners : r ≤ partners)
    (hincoming : 0 ≤ incoming)
    (hscore : 384 * (n * (114 * r + partners)) + n * incoming ≤
      384 * (2890 * n - 2854 * rich - 17320) + 346 * n) :
    r ≤ 25 ∧
      384 * (n * partners) + n * incoming ≤ 384 * ((2888 - 114 * r) * n - 2854 * rich) := by
  have hprod := Int.mul_nonneg (show 0 ≤ n by omega) hincoming
  have heq : n * (114 * r + partners) = 114 * (r * n) + n * partners := by grind
  have hsplit : (2888 - 114 * r) * n = 2888 * n - 114 * (r * n) := by grind
  have hrN := Int.mul_le_mul_of_nonneg_left hpartners (show 0 ≤ n by omega)
  rw [Int.mul_comm n r] at hrN
  refine ⟨?_, by omega⟩
  by_cases h : r ≤ 25
  · exact h
  have hlarge := Int.mul_le_mul_of_nonneg_right (show 26 ≤ r by omega) (show 0 ≤ n by omega)
  omega

/-- The increase in covered points pays for losing one repeated intersection per missed pivot. -/
theorem common_pivot_absorption (r n incoming twiceCovered : Int) (hr : 6 ≤ r) (hrMax : r ≤ 25)
    (hn : 5666 ≤ n) (hin : 0 ≤ incoming)
    (hcover : 768 * (n - 2888 + 114 * r) + 2 * incoming ≤ 384 * twiceCovered) :
    20 * ((n - 2888 + 114 * r) * (n - 2888 + 114 * r - 276)) + 20 * ((r - 3) * incoming) ≤
      5 * (twiceCovered * (twiceCovered - 552)) := by
  let base := n - 2888 + 114 * r
  change 768 * base + 2 * incoming ≤ 384 * twiceCovered at hcover
  have hdelta := Int.mul_le_mul_of_nonneg_right
    (show 768 * (r - 3) ≤ twiceCovered + 2 * base - 552 by dsimp [base] at hcover ⊢; omega)
    (show 0 ≤ twiceCovered - 2 * base by omega)
  rw [Int.mul_comm (twiceCovered + 2 * base - 552) (twiceCovered - 2 * base)] at hdelta
  have hmiss := Int.mul_le_mul_of_nonneg_left
    (show 2 * incoming ≤ 384 * (twiceCovered - 2 * base) by omega) (show 0 ≤ r - 3 by omega)
  have heq : twiceCovered * (twiceCovered - 552) - 4 * (base * (base - 276)) =
      (twiceCovered - 2 * base) * (twiceCovered + 2 * base - 552) := by grind
  have hdeltaNorm : (768 * (r - 3)) * (twiceCovered - 2 * base) =
      768 * ((r - 3) * (twiceCovered - 2 * base)) := by grind
  have hmissL : (r - 3) * (2 * incoming) = 2 * ((r - 3) * incoming) := by grind
  have hmissR : (r - 3) * (384 * (twiceCovered - 2 * base)) =
      384 * ((r - 3) * (twiceCovered - 2 * base)) := by grind
  change 20 * (base * (base - 276)) + 20 * ((r - 3) * incoming) ≤
    5 * (twiceCovered * (twiceCovered - 552))
  omega

private theorem window_margin_lower (r n leastRich bonus : Int)
    (hr : 6 ≤ r) (hn : 5666 ≤ n) (hbonus : 0 ≤ bonus) :
    let scaledBase := 5666 - 2888 + 114 * r
    let base := n - 2888 + 114 * r
    10 * (scaledBase * (scaledBase - 276)) - coverCharge r leastRich 5666 +
      10 * coverRebate r + bonus * 5666 +
      10 * ((r - 3) * (scaledBase - 5)) - 220 * leastRich
    ≤ 10 * (base * (base - 276)) - coverCharge r leastRich n +
      10 * coverRebate r + bonus * n + 10 * ((r - 3) * (base - 5)) - 220 * leastRich := by
  dsimp only
  let increment := n - 5666
  have hfactor :
      (10 * ((n - 2888 + 114 * r) * (n - 2888 + 114 * r - 276)) -
        coverCharge r leastRich n + bonus * n + 10 * ((r - 3) * (n - 2888 + 114 * r - 5))) -
      (10 * ((5666 - 2888 + 114 * r) * (5666 - 2888 + 114 * r - 276)) -
        coverCharge r leastRich 5666 + bonus * 5666 + 10 * ((r - 3) * (5666 - 2888 + 114 * r - 5))) =
      increment * (53339 + 130 * r + 10 * increment + bonus) := by
    dsimp [coverCharge, increment]
    grind
  have hnonneg := Int.mul_nonneg (show 0 ≤ increment by dsimp [increment]; omega)
    (show 0 ≤ 53339 + 130 * r + 10 * increment + bonus by dsimp [increment]; omega)
  omega

private theorem window_margin_at_base (r leastRich bonus : Int) :
    let k := 5666 - 2888 + 2736
    10 * ((5666 - 2888 + 114 * r) * (5666 - 2888 + 114 * r - 276)) -
      coverCharge r leastRich 5666 + 10 * coverRebate r + bonus * 5666 +
      10 * ((r - 3) * (5666 - 2888 + 114 * r - 5)) - 220 * leastRich =
    let constant := 10 * (k * (k - 276)) - 5666 * 51271 + 43913 * leastRich + 317640 +
      bonus * 5666 + 210 * (k - 5)
    let linear := -1140 * (2 * k - 276) + 2160 * 5666 - 1863 * leastRich - 12960 -
      10 * (k - 5 + 2394)
    constant + linear * (24 - r) + 131100 * ((24 - r) * (24 - r)) := by
  dsimp [coverCharge, coverRebate]
  grind

/-- The same exact pivot estimate pays for both zero and positive rich share. -/
theorem window_cover_contradiction (r n rich incoming twiceCovered : Int)
    (hr : 6 ≤ r) (hrMax : r ≤ 25) (hn : 5666 ≤ n) (hX : rich = 0 ∨ 10 ≤ rich)
    (hin : 0 ≤ incoming)
    (hcover : 768 * (n - 2888 + 114 * r) + 2 * incoming ≤ 384 * twiceCovered)
    (hupper : 5 * (twiceCovered * (twiceCovered - 552)) ≤
      2 * (coverCharge r rich n - (if rich = 0 then 47 * n else 0) - 10 * coverRebate r -
        10 * ((r - 3) * (n - 2888 + 114 * r - incoming - 5)) + 220 * rich)) : False := by
  let leastRich : Int := if rich = 0 then 0 else 10
  let bonus : Int := if rich = 0 then 47 else 0
  let base := n - 2888 + 114 * r
  have hproduct := common_pivot_absorption r n incoming twiceCovered hr hrMax hn hin hcover
  have hbonus : (if rich = 0 then 47 * n else 0) = bonus * n := by
    by_cases h : rich = 0 <;> simp [bonus, h]
  have hcredit : (r - 3) * (n - 2888 + 114 * r - incoming - 5) =
      (r - 3) * (base - 5) - (r - 3) * incoming := by dsimp [base]; grind
  have hexpand : coverCharge r leastRich n - coverCharge r rich n + 220 * (leastRich - rich) =
      (rich - leastRich) * (1863 * r - 799) := by dsimp [coverCharge]; grind
  have hmono := Int.mul_nonneg (show 0 ≤ rich - leastRich by dsimp [leastRich]; split <;> omega)
    (show 0 ≤ 1863 * r - 799 by omega)
  have htransfer := window_margin_lower r n leastRich bonus hr hn (by dsimp [bonus]; split <;> omega)
  have hendpoint : let k := 5666 - 2888 + 114 * r
      0 < 10 * (k * (k - 276)) - coverCharge r leastRich 5666 + 10 * coverRebate r + bonus * 5666 +
        10 * ((r - 3) * (k - 5)) - 220 * leastRich := by
    dsimp only
    rw [window_margin_at_base r leastRich bonus]
    by_cases h : rich = 0 <;> simp only [leastRich, bonus, h, ite_true, ite_false] <;>
      exact integer_quadratic_positive _ _ _ (24 - r) (by omega) (by decide) (by decide) (by decide) (by decide)
  dsimp only at htransfer hendpoint
  change _ ≤ 10 * (base * (base - 276)) - coverCharge r leastRich n + 10 * coverRebate r + bonus * n +
    10 * ((r - 3) * (base - 5)) - 220 * leastRich at htransfer
  change 20 * (base * (base - 276)) + _ ≤ _ at hproduct
  rw [hbonus, hcredit] at hupper
  omega

/-- Removing the charge of the points on the cubic preserves the outside-pair bound. -/
theorem cubic_charge_subtraction (n a rich insideCharge outsideCharge : Int)
    (hinside : 220 * a ≤ insideCharge) (hrich : 0 ≤ rich)
    (htotal : 2 * (insideCharge + outsideCharge) ≤ 740 * n - 731 * rich)
    (hpairs : a * (n - a) ≤ outsideCharge) :
    a * (n + 220 - a) ≤ 370 * n := by
  have hsplit : a * (n + 220 - a) = a * (n - a) + 220 * a := by grind
  omega

/-- A large component from the low-charge branch must contain most of the points. -/
theorem cubic_majority_of_cover (n a rich richPoints : Int) (hn : 5666 ≤ n)
    (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (ha : n - richPoints - 88 ≤ 14 * a)
    (hpairs : 2 * (a * (n - a)) ≤ 740 * n - 731 * rich - 4400) : 6 * n < 7 * a := by
  by_cases h : 6 * n < 7 * a
  · exact h
  · have hbound := Int.mul_nonneg (show 0 ≤ 14 * a - (n - richPoints - 88) by omega)
      (show 0 ≤ 13 * n + richPoints + 88 - 14 * a by omega)
    have heq : 196 * (a * (n - a)) - (n - richPoints - 88) * (13 * n + richPoints + 88) =
        (14 * a - (n - richPoints - 88)) * (13 * n + richPoints + 88 - 14 * a) := by grind
    have hmul := Int.mul_le_mul_of_nonneg_left (show 13 * n ≤ 13 * n + richPoints + 88 by omega)
      (show 0 ≤ n - richPoints - 88 by omega)
    have hbase := Int.mul_le_mul_of_nonneg_left (show 2 * n - rich ≤ 2 * (n - richPoints) by omega)
      (show 0 ≤ 13 * n by omega)
    have hscale : (13 * n) * (2 * (n - richPoints)) = 2 * ((n - richPoints) * (13 * n)) := by grind
    have hloss : (n - richPoints - 88) * (13 * n) =
        (n - richPoints) * (13 * n) - 1144 * n := by grind
    by_cases hscale : 5667 ≤ n
    · have hscale' := Int.mul_le_mul_of_nonneg_right (show 13 * (5667 : Int) ≤ 13 * n by omega)
        (show 0 ≤ 2 * n - rich by omega)
      omega
    · have hscale' := Int.mul_le_mul_of_nonneg_right (show 13 * (5666 : Int) ≤ 13 * n by omega)
        (show 0 ≤ 2 * n - rich by omega)
      omega

/-- A component found after excluding small charges gains the charge of each of its points. -/
theorem cubic_majority_of_charge (n a : Int) (hn : 5666 ≤ n) (ha : 381 ≤ a)
    (hpairs : a * (n + 220 - a) ≤ 370 * n) : 6 * n < 7 * a := by
  by_cases h : 6 * n < 7 * a
  · exact h
  · have hprod := Int.mul_nonneg (show 0 ≤ a - 381 by omega)
      (show 0 ≤ n + 220 - a - 381 by omega)
    have heq : a * (n + 220 - a) - 381 * (n + 220 - 381) =
        (a - 381) * (n + 220 - a - 381) := by grind
    omega

theorem cubic_tail (n a : Int) (hn : 5666 ≤ n) (hlarge : 6 * n < 7 * a) (haN : a ≤ n)
    (hpairs : a * (n - a) ≤ 370 * n) :
    n - a ≤ 431 ∧ n - 9 * (n - a + 1) ≥ 36 := by
  have hd : 0 ≤ n - a := by omega
  have h0 := Int.mul_le_mul_of_nonneg_right (show 6 * n ≤ 7 * a by omega) hd
  rw [Int.mul_assoc, Int.mul_assoc] at h0
  have hbound : n - a ≤ 431 := by
    by_cases h : n - a ≤ 431
    · exact h
    · have hmul := Int.mul_le_mul_of_nonneg_left
        (show 432 ≤ n - a by omega) (show 0 ≤ n by omega)
      have hgap := Int.mul_lt_mul_of_pos_left (show 7 * (370 : Int) < 6 * 432 by omega)
        (show 0 < n by omega)
      omega
  exact ⟨hbound, by omega⟩

/-- Pair counting bounds the size of a conic once it contains at least 36 points. -/
theorem conic_upper (n a k : Int) (ha : 36 ≤ a)
    (hsum : a + k = n) (hpairs : a * (a - k) ≤ 3 * n - k - 2) :
    24 * a ≤ 13 * n := by
  by_cases h : 24 * a ≤ 13 * n
  · exact h
  · have hprod := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ a - k by omega)
    omega

/-- The conic uses at most eight partners per block, including short blocks. -/
theorem conic_tail (n a richPoints rich : Int) (hn : 5666 ≤ n)
    (ha : n - richPoints - 88 ≤ 14 * a ∨ 381 ≤ a) (hhigh : 24 * a ≤ 13 * n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints)
    (hpoints : 12 * richPoints ≤ 5 * n) (hshare : 2 * richPoints ≤ rich)
    (hpairs : 5 * (a * (n - a - richPoints)) ≤ 1730 * n - 1709 * rich) : False := by
  let available := n - richPoints
  have hroom : 14 * a ≤ 13 * available := by dsimp [available]; omega
  by_cases hlarge : available - 88 ≤ 14 * a
  · have hprod := Int.mul_nonneg (show 0 ≤ 14 * a - available + 88 by omega)
      (show 0 ≤ 13 * available + 88 - 14 * a by omega)
    have hfactor : 196 * (a * (n - a - richPoints)) - (available - 88) * (13 * available + 88) =
        (14 * a - available + 88) * (13 * available + 88 - 14 * a) := by dsimp [available]; grind
    have hsquare : 0 ≤ (n - 20 * richPoints) * (n - 20 * richPoints) := by
      by_cases h : 0 ≤ n - 20 * richPoints
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have heq : 400 * (available * available) - n * (399 * n - 760 * richPoints) =
        (n - 20 * richPoints) * (n - 20 * richPoints) := by dsimp [available]; grind
    have hmul := Int.mul_le_mul_of_nonneg_left
      (show 399 * n - 380 * rich ≤ 399 * n - 760 * richPoints by omega) (show 0 ≤ n by omega)
    have hscale := Int.mul_le_mul_of_nonneg_right (show 196 * (375 : Int) ≤ 13 * n by omega)
      (show 0 ≤ 399 * n - 380 * rich by omega)
    have hnormal : (13 * n) * (399 * n - 380 * rich) = 13 * (n * (399 * n - 380 * rich)) := by grind
    have hsplit : (available - 88) * (13 * available + 88) =
        13 * (available * available) - 1144 * available + 88 * (available - 88) := by grind
    have hroom' : 88 ≤ available ∧ available ≤ n := by dsimp [available]; omega
    omega
  · have hsize : 381 ≤ a := by rcases ha with h | h <;> omega
    have hprod := Int.mul_le_mul_of_nonneg_right hsize (show 0 ≤ 14 * (n - a - richPoints) by
      dsimp [available] at hlarge; omega)
    have hscaled : a * (14 * (n - a - richPoints)) = 14 * (a * (n - a - richPoints)) := by grind
    dsimp [available] at hlarge
    omega

/-- The parity of the uncovered partner counts gives the required average discrepancy. -/
theorem near_cubic_defect (n m k excess D : Int) (even : Bool)
    (hk : 1 ≤ k) (hm : m = n - k) (hn : 9 * k + 36 ≤ n)
    (hexcess : excess ≤ if even then n - 2 else 2 * n - 2)
    (hD : D ≤ m * (k + 1 + (if even then 1 else 0)) + excess) :
    D ≤ m * (k + 3) + 2 * k - 2 ∧ 4 * D < m * (4 * (k + 3) + 1) := by
  have h1 : m * (k + 1) = m * (k + 3) - 2 * m := by grind
  have h2 : m * (k + 1 + 1) = m * (k + 3) - m := by grind
  have h4 : m * (4 * (k + 3) + 1) = 4 * (m * (k + 3)) + m := by grind
  cases even <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at hexcess hD <;> omega

/-- A difference of two support points has either small loss or nearly disjoint translates. -/
theorem near_cubic_gap (n m k excess loss : Int) (even : Bool)
    (hm : m = n - k) (hn : 9 * k + 36 ≤ n)
    (hexcess : excess ≤ if even then n - 2 else 2 * n - 2)
    (hloss : (m - loss) * (loss - 2 * (k + 1 + (if even then 1 else 0))) ≤ 2 * excess) :
    loss ≤ 2 * k + 7 ∨ m - 5 ≤ loss := by
  let cut := 2 * k + 8
  let base := k + 1 + (if even then 1 else 0)
  by_cases hlo : loss ≤ 2 * k + 7
  · exact Or.inl hlo
  by_cases hhi : m - 5 ≤ loss
  · exact Or.inr hhi
  have hleft : 0 ≤ loss - cut := by dsimp [cut]; omega
  have heq : (m - loss) * (loss - 2 * base) - (m - cut) * (cut - 2 * base) =
      (loss - cut) * (m + 2 * base - cut - loss) := by grind
  have hsecond : 0 ≤ m + 2 * base - cut - loss := by
    cases even <;> dsimp [base, cut] <;> omega
  have hprod := Int.mul_nonneg hleft hsecond
  change (m - loss) * (loss - 2 * base) ≤ 2 * excess at hloss
  cases even
  · have hnorm : (m - cut) * (cut - 2 * base) = 6 * (m - 2 * k - 8) := by dsimp [cut, base]; grind
    simp at hexcess
    omega
  · have hnorm : (m - cut) * (cut - 2 * base) = 4 * (m - 2 * k - 8) := by dsimp [cut, base]; grind
    simp at hexcess
    omega

/-- The initial exterior bound forces the dominant coset to be closed. -/
theorem near_cubic_initial_coset (m t s D : Int) (ht : 4 ≤ t) (hm : 8 * t + 12 ≤ m)
    (hs : 0 ≤ s) (hD : D ≤ m * t + 2 * t - 8) (houtside : s * (m - t - 5) ≤ D) :
    4 * s ≤ m ∧ D < (m - s) * (m - 2 * s) := by
  have hbudget := Int.mul_le_mul_of_nonneg_left
    (show 0 ≤ m - 3 * t - 19 by omega) (show 0 ≤ t by omega)
  have hnorm : t * (m - 3 * t - 19) =
      3 * (t * (m - t - 5)) - 2 * (m * t) - 4 * t := by grind
  have hsupply : 2 * D ≤ 3 * (t * (m - t - 5)) := by omega
  have hsbound : 2 * s ≤ 3 * t := by
    by_cases h : 2 * s ≤ 3 * t
    · exact h
    have hprod := Int.mul_lt_mul_of_pos_right (Int.not_le.mp h) (show 0 < m - t - 5 by omega)
    have hsa : (2 * s) * (m - t - 5) = 2 * (s * (m - t - 5)) := by grind
    have hta : (3 * t) * (m - t - 5) = 3 * (t * (m - t - 5)) := by grind
    omega
  have hquarter : 4 * s ≤ m := by omega
  refine ⟨hquarter, ?_⟩
  have hprod := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (show 3 * m ≤ 4 * (m - s) by omega) (show 0 ≤ m by omega))
    (Int.mul_le_mul_of_nonneg_left (show m ≤ 2 * (m - 2 * s) by omega) (show 0 ≤ 4 * (m - s) by omega))
  have hmprod := Int.mul_le_mul_of_nonneg_left (show 8 * t + 12 ≤ 3 * m by omega) (show 0 ≤ m by omega)
  have hn1 : (3 * m) * m = 3 * (m * m) := by grind
  have hn2 : (4 * (m - s)) * (2 * (m - 2 * s)) = 8 * ((m - s) * (m - 2 * s)) := by grind
  have hn3 : m * (8 * t + 12) = 8 * (m * t) + 12 * m := by grind
  rw [Int.mul_comm m (3 * m)] at hmprod
  omega

/-- Cross-coset discrepancies further bound the number of exterior support points. -/
theorem near_cubic_exterior (m t s D : Int) (ht : 4 ≤ t) (hm : 8 * t + 12 ≤ m)
    (hs : 0 ≤ s) (hquarter : 4 * s ≤ m) (hD : D ≤ m * t + 2 * t - 8)
    (hcross : 2 * (s * (m - 2 * s)) ≤ D) :
    3 * s ≤ 2 * t ∧ 22 * t + 36 ≤ 3 * (m - s) ∧ 11 * m ≤ 12 * (m - s) := by
  have hhalf := Int.mul_le_mul_of_nonneg_left (show m ≤ 2 * (m - 2 * s) by omega) hs
  have hn1 : s * (2 * (m - 2 * s)) = 2 * (s * (m - 2 * s)) := by grind
  have hs' : s ≤ t := by
    by_cases h : s ≤ t
    · exact h
    have hst := Int.mul_le_mul_of_nonneg_right (show t + 1 ≤ s by omega) (show 0 ≤ m by omega)
    have hn2 : (t + 1) * m = m * t + m := by grind
    omega
  have hthird := Int.mul_le_mul_of_nonneg_left (show 3 * m ≤ 4 * (m - 2 * s) by omega) hs
  have hsu : 3 * s ≤ 2 * t := by
    by_cases h : 3 * s ≤ 2 * t
    · exact h
    have hst := Int.mul_le_mul_of_nonneg_right (show 2 * t + 1 ≤ 3 * s by omega) (show 0 ≤ m by omega)
    have hn2 : (2 * t + 1) * m = 2 * (m * t) + m := by grind
    have hn3 : (3 * s) * m = s * (3 * m) := by grind
    have hn4 : s * (4 * (m - 2 * s)) = 4 * (s * (m - 2 * s)) := by grind
    omega
  exact ⟨hsu, by omega, by omega⟩

/-- The average translate loss and failed completions give a bound on holes in the coset. -/
theorem near_cubic_holes (m u t r D : Int) (ht : 4 ≤ t) (hr : 0 ≤ r)
    (hu : 22 * t + 36 ≤ 3 * u) (hm : 11 * m ≤ 12 * u)
    (havg : u * r ≤ (2 * t + 1) * (u + r))
    (hholes : r * (u - r) ≤ D) (hD : 4 * D < m * (4 * t + 1)) :
    r ≤ 2 * t := by
  have havg' := Int.mul_le_mul_of_nonneg_right
    (show 88 * (2 * t + 1) ≤ 27 * u by omega) (show 0 ≤ u + r by omega)
  have hn1 : (88 * (2 * t + 1)) * (u + r) = 88 * ((2 * t + 1) * (u + r)) := by grind
  have hn2 : (27 * u) * (u + r) = 27 * (u * u) + 27 * (u * r) := by grind
  have hr' : 61 * r ≤ 27 * u := by
    by_cases h : 61 * r ≤ 27 * u
    · exact h
    have hprod := Int.mul_lt_mul_of_pos_left (Int.not_le.mp h) (show 0 < u by omega)
    have hn3 : u * (27 * u) = 27 * (u * u) := by grind
    have hn4 : u * (61 * r) = 61 * (u * r) := by grind
    omega
  have hprod := Int.mul_le_mul_of_nonneg_left (show 5 * u ≤ 9 * (u - r) by omega) hr
  have hupper := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 * t + 1 by omega)
  have hn3 : r * (5 * u) = 5 * (u * r) := by grind
  have hn4 : r * (9 * (u - r)) = 9 * (r * (u - r)) := by grind
  have hn5 : (11 * m) * (4 * t + 1) = 11 * (m * (4 * t + 1)) := by grind
  have hn6 : (12 * u) * (4 * t + 1) = 48 * (u * t) + 12 * u := by grind
  by_cases h : r ≤ 2 * t
  · exact h
  have hprod' := Int.mul_le_mul_of_nonneg_left (show 2 * t + 1 ≤ r by omega) (show 0 ≤ u by omega)
  have hn7 : u * (2 * t + 1) = 2 * (u * t) + u := by grind
  have hut := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ t by omega)
  omega

/-- The coset's lost triples exceed the possible gain after restoring the exterior points. -/
theorem near_cubic_gain (u exterior holes triples cosetFormula target : Int)
    (hu : 42 ≤ u) (he : 1 ≤ exterior) (hr : 0 ≤ holes)
    (hroom : 2 * (exterior + holes) + 18 ≤ u)
    (hcost : 2 * (triples - cosetFormula) ≤
      -holes * (u - 5) + 2 * exterior * (6 + holes) + exterior * (exterior - 1))
    (hfloor : (exterior - holes) * (2 * u + exterior + holes - 3) - 4 ≤
      6 * (target - cosetFormula)) : triples < target := by
  have heq : (exterior - holes) * (2 * u + exterior + holes - 3) - 4 -
      3 * (-holes * (u - 5) + 2 * exterior * (6 + holes) + exterior * (exterior - 1)) =
      (2 * exterior + holes) * (u - (2 * (exterior + holes) + 18)) +
        2 * (exterior * exterior) + holes * holes + 6 * holes - 4 := by grind
  have hprod := Int.mul_nonneg (show 0 ≤ 2 * exterior + holes by omega)
    (show 0 ≤ u - (2 * (exterior + holes) + 18) by omega)
  have hsq := Int.mul_nonneg hr hr
  have hex := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ exterior by omega)
  simp only [Int.mul_one] at hex
  by_cases h : 2 ≤ exterior
  · have hsquare := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ exterior by omega)
    have hn : exterior * 2 = 2 * exterior := by grind
    omega
  · by_cases h' : 1 ≤ holes
    · omega
    · have he' : exterior = 1 := by omega
      have hr' : holes = 0 := by omega
      subst exterior
      subst holes
      simp at hcost hfloor
      omega

end OrchardThreshold
