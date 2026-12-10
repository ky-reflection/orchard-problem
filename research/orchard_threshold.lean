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

/-- Duplicated star edges pay star requests and the remaining face charges. -/
theorem shared_star_edge_budget (neighbors fourRequests twoRequests faceRequests : Int)
    (hneighbors : 2 ≤ neighbors) (hfour : 0 ≤ fourRequests) (htwo : 0 ≤ twoRequests)
    (hface : 0 ≤ faceRequests)
    (hsum : fourRequests + twoRequests + faceRequests ≤ neighbors)
    (higher : 0 < fourRequests → fourRequests + twoRequests + faceRequests ≤ neighbors - 1) :
    8 * fourRequests + 4 * twoRequests + 3 * faceRequests ≤ 8 * (neighbors - 1) := by
  by_cases h : 0 < fourRequests
  · have h' := higher h
    omega
  · omega

/-- Only the fourteen-edge cases need a charge to a higher-degree neighbor. -/
theorem ordinary_edge_savings (ordinary fourteen highIncidences saving : Int)
    (hfourteen : fourteen ≤ 2 * highIncidences)
    (hsaving : 16 * ordinary - 2 * fourteen ≤ saving) :
    16 * ordinary - 4 * highIncidences ≤ saving := by omega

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
    (hedges : edges ≤ 100 * ordinary + edgeFour + edgeRich - 192)
    (hcharge : charge ≤ 198 * ordinary + chargeFour + chargeRich - 384)
    (hiFour : intervalFour ≤ 24 * fourPairs) (hiRich : 10 * intervalRich ≤ 3 * richPairs)
    (heFour : edgeFour ≤ 100 * fourPairs) (heRich : 5 * edgeRich ≤ 11 * richPairs)
    (hqFour : chargeFour ≤ 198 * fourPairs) (hqRich : chargeRich ≤ 6 * richPairs) :
    10 * intervals ≤ 240 * n - 237 * richPairs - 1440 ∧
      5 * edges ≤ 500 * n - 489 * richPairs - 2960 ∧
      5 * charge ≤ 990 * n - 960 * richPairs - 5880 := by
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

/-- Recovered vertices reduce the charge of all joined and surviving intervals. -/
theorem extended_strip_budget (b2 b3 b4 c3 c4 c5 oldPartners uncovered : Int)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hc5 : 0 ≤ c5)
    (hboundary : 2 * b2 + 4 * b3 + 6 * b4 + 4 * c3 + 6 * c4 + 8 * c5 ≤ oldPartners)
    (hcovered : uncovered ≤ oldPartners - (2 * b2 + 4 * b3 + 6 * b4 + 4 * c3 + 6 * c4 + 8 * c5)) :
    let surviving := c3 + c4 + c5
    let original := surviving + b2 + b3 + b4
    let partners := oldPartners - (2 * b2 + 4 * b3 + 6 * b4 + 4 * c3 + 6 * c4 + 8 * c5) + surviving
    surviving ≤ original ∧ surviving ≤ partners ∧ uncovered ≤ partners - surviving ∧
      partners + 7 * surviving ≤ oldPartners + 2 * original + 2 * c3 ∧
      partners + 9 * surviving ≤ oldPartners + 2 * original + 4 * c3 + 2 * c4 := by
  dsimp
  omega

theorem surviving_intervals_charge (n rich ordinary faceSurplus highDegree unjoined : Int)
    (hdegree : 0 ≤ highDegree) (hpair : ordinary + rich ≤ n - 4)
    (heuler : ordinary = 3 + highDegree + faceSurplus) (hcharge : unjoined ≤ 2 * faceSurplus) :
    unjoined ≤ 2 * (n - 7 - rich) := by omega

theorem transverse_interval_charge (ordinary corners faceSurplus highDegree four : Int)
    (heuler : ordinary = 3 + highDegree + faceSurplus)
    (hfaces : corners ≤ 4 * faceSurplus) (hcharge : 2 * four ≤ 2 * corners) :
    2 * four ≤ 8 * ordinary - 24 - 8 * highDegree := by omega

/-- The duplicate edges pay for the surviving intervals with only exterior failures. -/
theorem exterior_interval_rebate (original seven nine c3 exterior transverse markedPartners : Int)
    (hc3 : 0 ≤ c3) (hext : 0 ≤ exterior)
    (hmarked : original ≤ markedPartners - 6 * c3 - 4 * exterior)
    (hseven : seven ≤ original + 2 * c3)
    (hnine : nine ≤ original + 4 * c3 + 2 * exterior + 2 * transverse) :
    seven ≤ markedPartners ∧ nine ≤ markedPartners + 2 * transverse := by omega

/-- Nontriple partners remain uncovered after the two edge credits. -/
theorem effective_interval_bound (n rich ordinary fourLines intervals uncovered weightedHigher : Int)
    (hfour : 0 ≤ fourLines) (hhigh : weightedHigher ≤ 2 * rich)
    (hpair : ordinary + 6 * fourLines + rich ≤ n - 4)
    (hexceptional : 2 * (ordinary + 6 * fourLines + rich) ≤ uncovered)
    (hweighted : 10 * intervals + uncovered ≤
      206 * ordinary - 408 + 108 * fourLines + weightedHigher + 2 * rich) :
    10 * intervals ≤ 204 * n - 202 * rich - 1224 ∧
      10 * intervals + uncovered ≤ 206 * n - 202 * rich - 1232 := by omega

theorem internal_partner_budgets (n rich intervals partners : Int)
    (hr : 10 * intervals ≤ 204 * n - 202 * rich - 1224)
    (hq : 10 * (partners + 9 * intervals) ≤ 2060 * n - 2020 * rich - 12320) :
    10 * (18 * intervals + partners) ≤ 3896 * n - 3838 * rich ∧
      10 * (27 * intervals + partners) ≤ 5732 * n - 5656 * rich ∧
      10 * (36 * intervals + partners) ≤ 7568 * n - 7474 * rich - 45368 ∧
      10 * (45 * intervals + partners) ≤ 9404 * n - 9292 * rich - 56384 ∧
      10 * (33 * intervals + partners) ≤ 6956 * n - 6868 * rich - 41696 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The constant term in the nine-partner budget forces a pivot of charge at most 205. -/
theorem final_pivot_average (n rich charge : Int) (hx : 0 ≤ rich)
    (hupper : 10 * charge ≤ 2060 * n - 2020 * rich - 12320) : charge < 206 * n := by omega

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

/-- Removing rich lines leaves all covered points on nonlinear components. -/
theorem long_cover_retention (available r missed components covered cap weight : Int)
    (hweight : 0 ≤ weight) (hscore : weight * r + missed + r ≤ cap)
    (htr : components ≤ r) (hcovered : available - missed ≤ covered) :
    available - cap + (weight + 1) * components ≤ covered := by
  have hmul := Int.mul_le_mul_of_nonneg_left htr (show 0 ≤ weight + 1 by omega)
  have hnorm : (weight + 1) * r = weight * r + r := by grind
  omega

/-- A pivot with low pair charge gives a sufficiently large component directly. -/
theorem low_pair_charge_cover (available components covered largest : Int)
    (havailable : 322 < available) (ht : 0 ≤ components) (htmax : components ≤ 16)
    (hcovered : available - 322 + 19 * components ≤ covered)
    (hsum : covered ≤ components * largest) :
    available - 18 ≤ 16 * largest := by
  have htpos : 0 < components := by
    by_cases hp : 0 < components
    · exact hp
    · have heq : components = 0 := by omega
      simp [heq] at hsum
      omega
  have hprod := Int.mul_nonneg (show 0 ≤ 16 - components by omega) (show 0 ≤ available - 322 by omega)
  have heq : 16 * (available - 322 + 19 * components) - components * (available - 18) =
      (16 - components) * (available - 322) := by grind
  by_cases h : available - 18 ≤ 16 * largest
  · exact h
  · have hlt := Int.mul_lt_mul_of_pos_left (show 16 * largest < available - 18 by omega) htpos
    have hcomm : components * (16 * largest) = 16 * (components * largest) := by grind
    omega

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

/-- When each point contributes at least 323, small pairs cover at most 10.9% of the eligible set. -/
theorem small_pair_union (n rich richPoints unionSize : Int) (hn : 3650 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hsmall : 7 * unionSize ≤ n - richPoints)
    (hpairs : 10 * (unionSize * (n - richPoints + 323 - unionSize)) ≤ 3896 * n - 3838 * rich) :
    1000 * unionSize < 109 * (n - richPoints) := by
  let available := n - richPoints
  by_cases h : 1000 * unionSize < 109 * available
  · dsimp [available] at h
    omega
  · have hprod := Int.mul_nonneg (show 0 ≤ 1000 * unionSize - 109 * available by omega)
      (show 0 ≤ 891 * available + 323000 - 1000 * unionSize by dsimp [available]; omega)
    have hfactor : 1000000 * (unionSize * (n - richPoints + 323 - unionSize)) -
        97119 * (available * available) - 35207000 * available =
        (1000 * unionSize - 109 * available) * (891 * available + 323000 - 1000 * unionSize) := by
      dsimp [available]; grind
    have hsquare : n * (n - rich) ≤ available * available :=
      available_square_lower n rich richPoints (by omega) hshare
    have hscale := Int.mul_le_mul_of_nonneg_right (show 354450000 ≤ 97119 * n by omega)
      (show 0 ≤ n - rich by omega)
    have hnormal : (97119 * n) * (n - rich) = 97119 * (n * (n - rich)) := by grind
    dsimp [available] at hprod hfactor hsquare
    omega

theorem large_charge_triple (r partners : Int) (hpartners : r ≤ partners)
    (hcharge : 701 ≤ 36 * r + partners) : 532 ≤ 27 * r + partners := by omega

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
theorem low_charge_pair_contradiction (n richPoints components covered : Int) (hn : 3426 ≤ n)
    (hpoints : 12 * richPoints ≤ 5 * n) (ht : components ≤ 18)
    (hcovered : n - richPoints - 700 + 37 * components ≤ covered)
    (hsum : 2000 * covered ≤ components * (109 * (n - richPoints))) : False := by
  let available := n - richPoints
  let cap := 109 * available - 74000
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ cap by dsimp [cap, available]; omega)
  change 2000 * covered ≤ components * (109 * available) at hsum
  have heq : components * (109 * available) = components * cap + 74000 * components := by
    dsimp [cap]; grind
  rw [heq] at hsum
  have htotal := Int.le_trans hsum (Int.add_le_add_right hbound (74000 * components))
  dsimp [cap, available] at htotal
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
    (hhot : 20000000 * budget < f - 2 * (scale * g + h) + 20000000 * discount)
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
  let cold := 2 * (scale * q + f) - 20000000 * budget
  let hot := f - 2 * (scale * g + h) + 20000000 * (discount - budget)
  have hmargin : n ≤ cold * (n - rich) + hot * rich := by
    have hc' := Int.mul_le_mul_of_nonneg_right (show 1 ≤ cold by dsimp [cold]; omega)
      (show 0 ≤ n - rich by omega)
    have hh' := Int.mul_le_mul_of_nonneg_right (show 1 ≤ hot by dsimp [hot]; omega) hrich0
    simp only [Int.one_mul] at hc' hh'
    omega
  have hsplit : cold * (n - rich) + hot * rich =
      2 * (scale * first) + f * (2 * n - rich) - 2 * (h * rich) -
      20000000 * (budget * n - discount * rich) := by
    rw [hnumber]
    dsimp [cold, hot]
    grind
  rw [hsplit, hfn] at hmargin
  omega

/-- The higher inside charge bounds a union of three small components. -/
theorem small_triple_union (n rich richPoints v : Int) (hn : 3722 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hsize : 14 * v ≤ 3 * (n - richPoints))
    (hpairs : 10 * (v * (n - richPoints + 532 - v)) ≤ 5732 * n - 5656 * rich) :
    10000 * v < 1561 * (n - richPoints) - 30 * rich := by
  by_cases h : 10000 * v < 1561 * (n - richPoints) - 30 * rich
  · exact h
  · have hf := union_floor n rich (n - richPoints) v 1561 30 532 hrich0 hrich
      (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact False.elim (union_floor_contradiction n rich richPoints (v * (n - richPoints + 532 - v))
      13173279 8304520000 207240 159600000 5732 5656 3722 hn (by decide) (by omega) hrich0 hrich hshare
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf hpairs)

theorem low_charge_nineteen_contradiction (n rich richPoints components covered : Int)
    (hn : 3722 ≤ n) (ht : components ≤ 19) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n)
    (hpoints : 12 * richPoints ≤ 5 * n) (hshare : 2 * richPoints ≤ rich)
    (hcovered : n - richPoints - 739 + 37 * components ≤ covered)
    (hsum : 30000 * covered ≤ components * (1561 * (n - richPoints) - 30 * rich)) : False := by
  let available := n - richPoints
  let cap := 1561 * available - 30 * rich - 1110000
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ cap by dsimp [cap, available]; omega)
  change 30000 * covered ≤ components * (1561 * available - 30 * rich) at hsum
  have heq : components * (1561 * available - 30 * rich) = components * cap + 1110000 * components := by
    dsimp [cap]; grind
  rw [heq] at hsum
  have htotal := Int.le_trans hsum (Int.add_le_add_right hbound (1110000 * components))
  dsimp [cap, available] at htotal
  omega

theorem four_component_relative (n rich richPoints v : Int) (hn : 3811 ≤ n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (hsize : 14 * v ≤ 4 * (n - richPoints))
    (hpairs : 10 * (v * (n - richPoints + 740 - v)) ≤ 7568 * n - 7474 * rich) :
    10000 * v < 1997 * (n - richPoints) - 2 * rich := by
  by_cases h : 10000 * v < 1997 * (n - richPoints) - 2 * rich
  · exact h
  · have hf := union_floor n rich (n - richPoints) v 1997 2 740 hrich0 hrich
      (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact False.elim (union_floor_contradiction n rich richPoints (v * (n - richPoints + 740 - v))
      15981991 14777800000 12016 14800000 7568 7474 3811 hn (by decide) (by omega) hrich0 hrich hshare
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf hpairs)

theorem low_charge_twenty_contradiction (n rich richPoints components covered : Int)
    (hn : 3811 ≤ n) (ht : components ≤ 20) (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hshare : 2 * richPoints ≤ rich)
    (hpoints : 12 * richPoints ≤ 5 * n)
    (hcovered : n - richPoints - 205 + 10 * components ≤ covered)
    (hsum : 40000 * covered ≤ components * (1997 * (n - richPoints) - 2 * rich)) : False := by
  let available := n - richPoints
  let cap := 1997 * available - 2 * rich - 400000
  have hbound := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ cap by dsimp [cap, available]; omega)
  change 40000 * covered ≤ components * (1997 * available - 2 * rich) at hsum
  have heq : components * (1997 * available - 2 * rich) = components * cap + 400000 * components := by
    dsimp [cap]; grind
  rw [heq] at hsum
  have htotal := Int.le_trans hsum (Int.add_le_add_right hbound (400000 * components))
  dsimp [cap, available] at htotal
  omega

/-- In the final branch a pivot of charge at most 205 has twenty strips. -/
theorem finite_pivot_strip_count (r partners : Int) (hq : r ≤ partners)
    (hmin : 740 ≤ 36 * r + partners) (hmax : 9 * r + partners ≤ 205) : r = 20 := by omega

theorem finite_pivot_min_charge (r partners : Int) (hq : r ≤ partners)
    (hmin : 740 ≤ 36 * r + partners) : 200 ≤ 9 * r + partners := by omega

theorem finite_eligible_charge (n rich richPoints onRich charge pairRebate : Int)
    (htotal : charge + onRich ≤ 206 * (n - pairRebate) - 202 * rich - 1232)
    (honRich : 200 * richPoints ≤ onRich) (hshare : 2 * richPoints ≤ rich) :
    charge ≤ 206 * (n - richPoints) - 199 * rich - 1232 - 206 * pairRebate := by omega

theorem finite_rich_pair_limit (n rich : Int)
    (hn : n ≤ 3810) (hbudget : 199 * rich + 1232 ≤ 6 * n) : rich ≤ 108 := by omega

theorem finite_mixed_quartet_min (r partners : Int) (hq : r ≤ partners)
    (hmin : 740 ≤ 36 * r + partners) : 680 ≤ 33 * r + partners := by omega

private def finalGroupCut (available inside budget : Int) : Nat → Int → Int → Int
  | 0, _, high => high
  | fuel + 1, low, high =>
      let middle := (low + high) / 2
      if 10 * middle * (available + inside - middle) ≤ budget then
        finalGroupCut available inside budget fuel middle high
      else
        finalGroupCut available inside budget fuel low middle

/-- The rebate increases by at most the full charge when the interval count grows. -/
theorem quartet_rebate_monotone (weight rebate floor actual upper : Int)
    (hactual : actual ≤ upper) (hrebate0 : 0 ≤ rebate) (hrebate : rebate ≤ weight) :
    weight * actual - rebate * max 0 (actual - floor) ≤
      weight * upper - rebate * max 0 (upper - floor) := by
  have hgap : max 0 (upper - floor) - max 0 (actual - floor) ≤ upper - actual := by omega
  have hreduced := Int.mul_le_mul_of_nonneg_left hgap hrebate0
  have hweight := Int.mul_le_mul_of_nonneg_right hrebate (show 0 ≤ upper - actual by omega)
  rw [Int.mul_sub, Int.mul_sub] at hreduced
  rw [Int.mul_sub, Int.mul_sub] at hweight
  omega

private def unionCut (available inside budget : Int) : Int × Bool :=
  let cutoff := finalGroupCut available inside budget 10 0 (available / 4 + 1)
  (cutoff, decide (budget < 10 * cutoff * (available + inside - cutoff)))

private def budgets (n rich pairRebate : Int) : Int × Int :=
  (204 * (n - pairRebate) - 202 * rich - 1224, 2060 * (n - pairRebate) - 2020 * rich - 12320)

private def pairedUnionSize (pairs components group : Int) : Int :=
  1 + 2 * (group * (pairs / components) + min group (pairs % components))

private def nontriplePairFloor (n minimumPartnerCharge : Int) : Int :=
  (minimumPartnerCharge * n + 408 + 205) / 206

theorem nontriple_inside_credit (r uncovered minimumStripCharge : Int)
    (h : minimumStripCharge ≤ 37 * r + uncovered) :
    20 * minimumStripCharge ≤ 74 * (10 * r + uncovered) - 54 * uncovered := by omega

private def outsidePartnerBound (size step shared parity stripSpan minimumStripCharge credit : Int) : Int :=
  let lastStrip := max ((minimumStripCharge + stripSpan - 1) / stripSpan)
    ((size + shared + step - 1) / step)
  (List.range (lastStrip.toNat + 1)).foldl (fun maximum (index : Nat) =>
    let strips := Int.ofNat index
    if strips = 0 ∧ 0 < shared then maximum else
      let minimum := max 0 (minimumStripCharge - stripSpan * strips)
      let uncoveredMinimum := minimum + (parity - minimum) % 2
      let saturation := size + shared - step * strips
      let below := saturation - (saturation - parity) % 2
      [uncoveredMinimum, max uncoveredMinimum below, max uncoveredMinimum (below + 2)].foldl
        (fun current uncovered =>
          let charge := step * strips + uncovered - shared
          let crossing := min size charge
          let outside := min uncovered (max 0 (charge - size))
          max current (16 * stripSpan * crossing + credit * outside
            - 2 * stripSpan * (10 * strips + uncovered)))
        maximum) (-1000000000)

private structure PartnerBounds where
  cubicStep : Int
  tables : Array (Array Int)
  deriving Inhabited

/-- The same local bounds are reused at each size of the full configuration. -/
@[noinline]
private def partnerBoundsForGroup (group stripSpan minimumStripCharge credit : Int) : PartnerBounds :=
  let cubicStep := 9 * group
  let length := (group * 3810 / 16 + 1).toNat
  let tables := (List.range 8).toArray.map fun index =>
    let step := if index % 2 = 0 then cubicStep else cubicStep - 3
    let shared := if index / 2 % 2 = 0 then 0 else group - 1
    let parity := Int.ofNat (index / 4)
    (List.range length).toArray.map fun size =>
      outsidePartnerBound (Int.ofNat size) step shared parity stripSpan minimumStripCharge credit
  ⟨cubicStep, tables⟩

private def PartnerBounds.lookup (bounds : PartnerBounds) (size step shared parity : Int) : Int :=
  let index := 4 * parity.toNat + (if shared = 0 then 0 else 2) +
    (if step = bounds.cubicStep then 0 else 1)
  let table := bounds.tables[index]!
  table[size.toNat]?.getD 1000000000

private def nontripleUnionCut (bounds : PartnerBounds)
    (n available step shared stripSpan minimumStripCharge partnerCost
    nontriplePairs incoming credit : Int) (lowerCap : Option Int) (discount : Int) : Nat → Int → Int
  | 0, limit => limit
  | fuel + 1, limit =>
    if limit ≤ 2 then limit else
      let parity := (n - 1) % 2
      let (inside, deficit) := match lowerCap with
        | none => (20 * minimumStripCharge, 0)
        | some cap =>
          let uncoveredWeight := 2 * (stripSpan - credit)
          (20 * minimumStripCharge + uncoveredWeight * (2 + cap),
            uncoveredWeight * (discount + (2 + cap - parity) * (n - available)))
      let size := limit - 1
      let ordinary := bounds.lookup size step 0 parity
      let common := if shared = 0 then ordinary else bounds.lookup size step shared parity
      let outside := max ordinary common
      let scale := 16 * stripSpan
      let budget := 2 * stripSpan * partnerCost
        - 20 * credit * nontriplePairs - 10 * inside * size
        + 10 * (n - size) * common + 10 * (outside - common) * incoming
        + 10 * (n - available) * max 0 (scale * size - common - inside)
        + 10 * deficit
      if 10 * scale * size * (n - size) ≤ budget then limit
      else nontripleUnionCut bounds n available step shared stripSpan minimumStripCharge partnerCost
        nontriplePairs incoming credit lowerCap discount fuel size

private def extraPointsFillGroup (pairs components group cutoff : Int) : Bool :=
  let full := (cutoff - 2) / 2 / group
  let extra := cutoff - (2 * group * full + 1)
  decide ((cutoff - 2) / 2 % group = 0 ∧ 1 ≤ extra ∧ extra ≤ 4 ∧
    group * full + (components - group) * (full - 1) < pairs ∧
    components * (full - 1) + group + extra ≤ pairs)

private def verifyLowPivotCase (bounds : PartnerBounds) (n rich group coverCap stripSpan stripCharge
    cubicFloor mixedFloor minimumPartner : Int) : Bool :=
  let pairRebate := if n % 3 = 0 then 2 else 0
  let parity := (n - 1) % 2
  let (intervalCost, partnerCost) := budgets n rich pairRebate
  let nontriplePairs := nontriplePairFloor n (minimumPartner + parity)
  let cubicStep := 9 * group
  let mixedStep := cubicStep - 3
  if min intervalCost partnerCost < 0 then
    true
  else
    let available := max (n - rich / 2) ((7 * n + 11) / 12)
    let (cubic, valid) := unionCut available cubicFloor ((cubicStep - 10) * intervalCost + partnerCost)
    let (mixed, mixedValid) := unionCut available mixedFloor ((mixedStep - 10) * intervalCost + partnerCost)
    let closesCover := fun cubic mixed =>
      (List.range (coverCap / 37 + 1 - group).toNat).all fun index =>
        let components := group + Int.ofNat index
        let cap := coverCap - 37 * components
        let uncovered := cap - (cap - n + 1) % 2
        let pairs := (n - 1 - uncovered) / 2
        (decide (cubic ≤ pairedUnionSize pairs components group) ||
          (decide (components = coverCap / 37) && extraPointsFillGroup pairs components group cubic)) &&
          (if rich = 0 then true else
            decide (2 ≤ mixed ∧ mixed ≤ cubic ∧
              (components - group) * (cubic - 1) + group * (mixed - 1) < group * (available - uncovered)))
    valid && (rich == 0 || mixedValid) &&
      (if closesCover cubic mixed then true else
        let strongerCubic := nontripleUnionCut bounds n available cubicStep 0 stripSpan stripCharge
          partnerCost nontriplePairs 0 (stripSpan - 10) none 0 cubic.toNat cubic
        let strongerMixed := if rich = 0 then 0 else nontripleUnionCut bounds n available mixedStep 0 stripSpan
          stripCharge partnerCost nontriplePairs 0 (stripSpan - 10) none 0 mixed.toNat mixed
        closesCover strongerCubic strongerMixed)

/-- The finite pair-cover estimate applies below the affine pair bound. -/
theorem finite_pair_pivot_certificate :
    (let bounds := partnerBoundsForGroup 2 19 323 9
     (List.range 224).all (fun index =>
      let n := 3426 + index
      (List.range (n - 3)).all (fun rich =>
        if rich = 0 ∨ 10 ≤ rich then verifyLowPivotCase bounds n rich 2 700 19 323 306 255 170 else true))) = true := by
  native_decide

/-- The finite triple-cover estimate applies below the affine triple bound. -/
theorem finite_triple_pivot_certificate :
    (let bounds := partnerBoundsForGroup 3 37 701 27
     (List.range 258).all (fun index =>
      let n := 3464 + index
      (List.range (n - 3)).all (fun rich =>
        if rich = 0 ∨ 10 ≤ rich then verifyLowPivotCase bounds n rich 3 739 37 701 513 456 190 else true))) = true := by
  native_decide

private def cheapPivotCutoffs (bounds : PartnerBounds) (n rich available intervalCost partnerCost
    pairBudget stripCharge : Int) : Int × Int × Bool :=
  let cutoff := fun step inside =>
    let (initial, valid) := unionCut available inside ((step - 10) * intervalCost + partnerCost)
    let bound := nontripleUnionCut bounds n available step 0 37 stripCharge partnerCost
      pairBudget 0 27 none 0 initial.toNat initial
    (bound, valid)
  let (cubic, cubicValid) := cutoff 27 513
  let (mixed, mixedValid) := cutoff 24 456
  (cubic, mixed, cubicValid && (rich == 0 || mixedValid))

private def cheapTripleCoverCloses (n rich available cubic mixed components uncovered : Int)
    (pairCut : Option Int) : Bool :=
  let pairs := (n - 1 - uncovered) / 2
  (decide (cubic ≤ pairedUnionSize pairs components 3) ||
    (decide (components = 19) && (extraPointsFillGroup pairs components 3 cubic ||
      match pairCut with
      | none => false
      | some cut => decide ((1711 ≤ pairs ∧ cut ≤ 366) ∨
        (1713 ≤ pairs ∧ cut ≤ 367 ∧ cubic ≤ 548) ∨
        (1711 ≤ pairs ∧ cut ≤ 367 ∧ cubic ≤ 547))))) &&
  (rich == 0 || decide (2 ≤ mixed ∧ mixed ≤ cubic ∧
    (components - 3) * (cubic - 1) + 3 * (mixed - 1) < 3 * (available - uncovered)))

/-- At sizes 3426 through 3442, successive exclusions raise the strip charge. -/
theorem finite_bootstrap_strip_certificate :
    (let tables := (List.range 19).toArray.map (fun index =>
       partnerBoundsForGroup 3 37 (701 + Int.ofNat index) 27)
     let pairTables := (List.range 19).toArray.map (fun index =>
       partnerBoundsForGroup 2 37 (701 + Int.ofNat index) 27)
     ([3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3437, 3438, 3439, 3440, 3441, 3442] : List Int).all fun n =>
       let parity := (n - 1) % 2
       let rebate := if n % 3 = 0 then 2 else 0
       let minimum := 10 * (190 + parity) * n
       let (_, excessCost) := budgets n 285 rebate
       decide (excessCost < minimum) && (List.range 285).all (fun rich =>
         if rich = 0 ∨ 10 ≤ rich then
           let (intervalCost, partnerCost) := budgets n rich rebate
           if partnerCost < minimum then true else
             let available := max (n - rich / 2) ((7 * n + 11) / 12)
             let steps := if n = 3426 then 7 else if n = 3427 then 4 else if n = 3428 then 9 else if n = 3429 then 10
               else if n = 3430 then 7 else if n = 3431 then 12 else if n = 3432 then 9 else
               if n = 3433 then 14 else if n = 3434 then 11 else if n = 3435 then 16 else
               if n = 3436 then 13 else if n % 2 = 1 then 18 else 19
             (List.range steps).all (fun index =>
               let charge := 701 + Int.ofNat index
               let (cubic, mixed, valid) := cheapPivotCutoffs tables[index]! n rich available
                 intervalCost partnerCost (n - 4 - rebate) charge
               let (pairCut, pairValid) := if n ≤ 3440 then
               let (initial, check) := unionCut available 342 (8 * intervalCost + partnerCost)
               let cut := nontripleUnionCut pairTables[index]! n available 18 0 37 charge partnerCost
                 (n - 4 - rebate) 0 27 none 0 initial.toNat initial
               (some cut, check)
               else (none, true)
             valid && pairValid && (List.range (charge / 37 - 2).toNat).all (fun offset =>
                 let components := 3 + Int.ofNat offset
                 let cap := charge - 37 * components
                 let uncovered := cap - (cap - parity) % 2
                 cheapTripleCoverCloses n rich available cubic mixed components uncovered pairCut))
         else true)) = true := by
  native_decide

/-- Below 3464, a pivot of charge at most 205 must still use twenty strips. -/
theorem finite_cheap_pivot_certificate :
    (let bounds := partnerBoundsForGroup 3 37 701 27
     (List.range 21).all (fun index =>
      let n := 3443 + Int.ofNat index
      let parity := (n - 1) % 2
      let rebate := if n % 3 = 0 then 2 else 0
      let minimum := 10 * (190 + parity) * n
      let (_, excessCost) := budgets n 285 rebate
      let uncovered := 14 + parity
      decide (excessCost < minimum) && (List.range 285).all (fun rich =>
        if rich = 0 ∨ 10 ≤ rich then
          let (intervalCost, partnerCost) := budgets n rich rebate
          if partnerCost < minimum then true else
            let available := max (n - rich / 2) ((7 * n + 11) / 12)
            let (cubic, mixed, valid) := cheapPivotCutoffs bounds n rich available intervalCost
              partnerCost (n - 4 - rebate) 701
            valid && (List.range 17).all (fun index =>
              cheapTripleCoverCloses n rich available cubic mixed (3 + Int.ofNat index) uncovered none)
        else true))) = true := by
  native_decide

private def verifyFinalGroupCut (n available group step intervalCost partnerCost incoming : Int)
    (lowerCap : Option Int) (lowCount : Int) : Int × Bool :=
  let weight := step - 10
  let parity := (n - 1) % 2
  let richPoints := n - available
  let upper := group * n / 16 + 1
  let groupCut := fun (available inside budget : Int) =>
    let cutoff := finalGroupCut available inside budget 12 0 upper
    (cutoff, decide (budget < 10 * cutoff * (available + inside - cutoff)))
  let refineCut := fun (previous : Int × Bool) =>
    let (limit, valid) := previous
    let sizeUpper := limit - 1
    let pivotWeight := max 0 (min weight (sizeUpper - 20 * weight - 211 + group - parity))
    let cut := fun (current : Int × Bool) (intervalWeight : Int) =>
      let offTwenty := min (min (740 + parity) (intervalWeight + 714 - parity))
        (min (18 * intervalWeight + 254 + parity) (19 * intervalWeight + 228 - parity))
      let lowCharge := min offTwenty (20 * intervalWeight + 200 + parity)
      let inside := match lowerCap with
        | none => lowCharge
        | some cap => min offTwenty (20 * intervalWeight + 202 + cap)
      let highStripBound := sizeUpper - 21 * (10 + intervalWeight) - parity
      let outside := max (20 * (weight - intervalWeight)) highStripBound
      let shared := max (20 * (weight - intervalWeight) - (group - 1)) highStripBound
      let budget := partnerCost + intervalWeight * intervalCost + 10 * n * shared
        + 10 * (outside - shared) * incoming + 10 * richPoints * max 0 (sizeUpper - inside - shared)
        + 10 * (inside - lowCharge) * (lowCount + richPoints)
      let (newCut, newValid) := groupCut n (inside + shared) budget
      (min current.1 newCut, current.2 && newValid)
    [0, min weight 27, weight, pivotWeight].foldl cut (limit, valid)
  let initial := groupCut available (min (20 * step) 740) (weight * intervalCost + partnerCost)
  (List.range 6).foldl (fun result _ => refineCut result) initial

private def verifyCubicGroup (cutoff n uncovered group : Int) : Bool :=
  let pairs := (n - 1 - uncovered) / 2
  let topPairs := (cutoff - 2) / 2
  let full := topPairs / group
  let extra := cutoff - (2 * group * full + 1)
  decide (cutoff ≤ pairedUnionSize pairs 20 group ∨
    topPairs % group = 0 ∧ 19 * full < pairs ∧ 20 * full - 20 + group + extra ≤ pairs)

private def verifyFinalPivotCase (boundTables splitTables : Array PartnerBounds) (n rich : Int) : Bool :=
  let pairRebate := if n % 3 = 0 then 2 else 0
  let deficit := 199 * rich + 1232 + 206 * pairRebate
  let cap := 6 - (deficit + n - 1) / n
  let parity := (n - 1) % 2
  let uncovered := cap - (cap - parity) % 2
  if uncovered < 0 then
    true
  else
    let available := n - rich / 2
    let (intervalCost, partnerCost) := budgets n rich pairRebate
    let capDeficit := fun cap =>
      let availableBound := if cap < 4 then n else available
      deficit + (cap - 4) * availableBound
    let familySize := fun cap =>
      let spread := cap + 2 - parity
      (capDeficit cap + spread - 1) / spread
    let lowPivots := familySize uncovered
    let omissions := (37 * partnerCost - 74000 * n) / 270
    let nontriplePairs := nontriplePairFloor n (200 + parity)
    let incoming := omissions / lowPivots
    if lowPivots < 1 then
      false
    else if omissions < 2 * nontriplePairs then
      true
    else
      let closesCover := fun partners incomingBound lowerCap lowCount =>
        [4, 5].any fun (group : Int) =>
          let (cubic, cubicValid) := verifyFinalGroupCut n available group (9 * group)
            intervalCost partnerCost incomingBound lowerCap lowCount
          cubicValid && verifyCubicGroup cubic n partners group &&
            (if rich = 0 then true else
              let (mixed, mixedValid) := verifyFinalGroupCut n available group (9 * group - 3)
                intervalCost partnerCost incomingBound lowerCap lowCount
              mixedValid && decide (2 ≤ mixed ∧ mixed ≤ cubic ∧
                (20 - group) * (cubic - 2) + group * (mixed - 2) < group * (available - 1 - partners)))
      let closesPartnerCover := fun (cap family : Int) (lowerCap : Option Int) (discount : Int) =>
        if family < 1 then false else
          let incomingBound := min (omissions / family) (cap + (omissions - 2 * nontriplePairs) / family)
          [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4].any fun (group : Int) =>
            let bounds := (if lowerCap.isSome then splitTables else boundTables)[group.toNat]!
            let upper := group * n / 16 + 1
            let cutoff := fun step =>
              let inside := min (20 * step) 740
              let budget := partnerCost + (step - 10) * intervalCost
              let initial := if group ≤ 8 ∧ budget < 10 * upper * (available + inside - upper) then
                finalGroupCut available inside budget 12 0 upper else upper
              nontripleUnionCut bounds n available step (group - 1) 37 740 partnerCost
                nontriplePairs incomingBound (if lowerCap.isSome then 0 else 27) lowerCap discount initial.toNat initial
            let cubic := cutoff (9 * group)
            verifyCubicGroup cubic n cap group &&
              (if rich = 0 then true else
                let mixed := cutoff (9 * group - 3)
                decide (2 ≤ mixed ∧ mixed ≤ cubic ∧
                  (20 - group) * (cubic - 2) + group * (mixed - 2) < group * (available - 1 - cap)))
      if closesCover uncovered incoming none 0 then true
      else if ((List.range 3).any fun index =>
          let lowerCap := parity + 2 * index
          if lowerCap < uncovered then
            closesCover lowerCap (omissions / 64) none 0 &&
              closesCover uncovered incoming (some lowerCap) 63
          else false) then true
      else
        let caps := [parity, parity + 2, parity + 4]
        let closesLargerFamily := fun (cap lowerCap discount : Int) =>
          let width := cap - lowerCap
          let count := (capDeficit cap - discount + width - 1) / width
          closesPartnerCover cap (max (familySize cap) count) (some lowerCap) discount
        caps.any (fun cap => closesPartnerCover cap (familySize cap) none 0) ||
          caps.any (fun cap => caps.any fun lowerCap =>
            if lowerCap < cap then
              [64, 128, 160].any fun splitSize =>
                closesPartnerCover lowerCap splitSize none 0 &&
                  closesLargerFamily cap lowerCap ((lowerCap + 2 - parity) * (splitSize - 1))
            else false) ||
          (let (lowSize, middleSize) := if parity = 0 then (152, 212) else (176, 140)
           let discount := 2 * (lowSize - 1)
           closesPartnerCover parity lowSize none 0 &&
             closesPartnerCover (parity + 2) middleSize (some parity) discount &&
             closesLargerFamily (parity + 4) (parity + 2) (discount + 2 * (middleSize - 1)))

/-- The uncovered minimum permits a larger nontriple credit at the boundary. -/
theorem boundary_inside_charge (strips uncovered : Int) (h : 152 * (20 - strips) ≤ uncovered)
    (hu : 0 ≤ uncovered) :
    14800 ≤ 740 * strips + 6 * uncovered ∧
      (strips ≠ 20 → 14812 ≤ 740 * strips + 6 * uncovered ∧
        14936 ≤ 740 * strips + 34 * uncovered) := by
  by_cases hlow : strips < 20 <;> omega

/-- The odd boundary sizes use the two-cubic cutoff and three pivot families. -/
theorem finite_final_boundary_certificate :
    ([3575, 3577].all (fun (n : Int) =>
     let (slope, middleFamily, middleGroup, highCredit) :=
       if n = 3577 then (154, 18, 5, 20) else (152, 184, 4, 34)
     let (_, partnerCost) := budgets n 0 0
     let nontriplePairs := nontriplePairFloor n 200
     let pairBounds := partnerBoundsForGroup 2 37 740 27
     let upper := n / 8 + 1
     let pairCut := nontripleUnionCut pairBounds n n 18 0 37 740 partnerCost nontriplePairs
       0 27 none 0 upper.toNat upper
     let omissions := slope * (partnerCost - 2000 * n) / (10 * (slope - 10))
     let highDiscount := 36 + 2 * (middleFamily - 1)
     let highFamily := (1232 - highDiscount) / 2
     let valid := fun (cap family group credit : Int) (lowerCap : Option Int) (discount : Int) =>
       let bounds := partnerBoundsForGroup group 37 740 credit
       let intersectFamilies := n = 3575 ∧ cap = 4
       let incoming := if intersectFamilies then 86 else
         min (omissions / family) (cap + (omissions - 2 * nontriplePairs) / family)
       let limit := group * n / 16 + 1
       let cutoff := nontripleUnionCut bounds n n (9 * group) (group - 1) 37 740 partnerCost
         nontriplePairs incoming credit lowerCap discount limit.toNat limit
       if intersectFamilies then
         let totalIncoming := omissions - 2 * nontriplePairs + 4 * family
         let smallest := totalIncoming / family
         decide (cutoff ≤ 723 ∧ (n - 1 - cap) / 2 = 1785 ∧ (n - 19) / 16 < family ∧
           family - 329 = incoming ∧ smallest ≤ incoming ∧
           totalIncoming < (family - 90) * (incoming + 1 - smallest) + 90 * smallest)
       else verifyCubicGroup cutoff n cap group
     decide (pairCut ≤ 365 ∧ 20 * slope ≤ n - (n - 19) / 16) &&
       (List.range 18).all (fun index =>
         let r := 2 + Int.ofNat index
         decide (slope * (20 - r) ≤ n - 3 - 180 * r)) &&
       valid 0 19 5 34 none 0 && valid 2 middleFamily middleGroup 34 (some 0) 36 &&
       valid 4 highFamily 4 highCredit (some 2) highDiscount)) = true := by
  native_decide

/-- The eligible pivots at the even boundary pay the stronger inside charge. -/
theorem even_boundary_inside_charge (strips uncovered : Int)
    (h : 151 * (20 - strips) ≤ uncovered) (hu : 1 ≤ uncovered) :
    14820 ≤ 740 * strips + 20 * uncovered ∧
      (strips ≠ 20 → 14900 ≤ 740 * strips + 20 * uncovered) := by
  by_cases hlow : strips < 20 <;> omega

/-- The even boundary uses a four-cubic cutoff and, at zero rich pairs, the ordinary-line count. -/
theorem finite_even_final_boundary_certificate :
    ([0, 10].all (fun (rich : Int) =>
     let n := 3576
     let available := n - rich / 2
     let (_, partnerCost) := budgets n rich 2
     let nontriplePairs := nontriplePairFloor n 201
     let (smallGroup, maxCutoff, slope) := if rich = 0 then (3, 546, 151) else (2, 365, 153)
     let smallBounds := partnerBoundsForGroup smallGroup 37 740 27
     let upper := smallGroup * n / 16 + 1
     let smallCut := nontripleUnionCut smallBounds n available (9 * smallGroup) 0 37 740
       partnerCost nontriplePairs 0 27 none 0 upper.toNat upper
     let omissions := slope * (partnerCost - 2000 * n) / (10 * (slope - 10)) + 200 * (n - available)
     let bounds := partnerBoundsForGroup 4 37 740 27
     let valid := fun (cap family lowerCap discount : Int) =>
       let incoming := min (omissions / family) (cap + (omissions - 2 * nontriplePairs) / family)
       let limit := n / 4 + 1
       let cutoff := nontripleUnionCut bounds n available 36 3 37 740 partnerCost
         nontriplePairs incoming 27 (some lowerCap) discount limit.toNat limit
       let outside := family - 901 - incoming
       decide (cutoff ≤ 723) &&
         (if cap < 5 then verifyCubicGroup cutoff n cap 4
          else decide ((n - 1 - cap) / 2 = 1785 ∧ (n - 19) / 16 < family) &&
            [3, 4, 5].all (fun b => decide (n - 6 < b * outside - b * (b - 1) - 180 * b * (5 - b))))
     decide (smallCut ≤ maxCutoff ∧
         20 * slope ≤ n - 1 - (smallGroup - 1) * ((n - 19) / 16 - 1)) &&
       (List.range (20 - smallGroup).toNat).all (fun index =>
         let r := smallGroup + Int.ofNat index
         decide (slope * (20 - r) ≤ n - 1 - 180 * r - 2 * (smallGroup - 1))) &&
       (if rich = 0 then valid 1 30 (-1) 0 && valid 3 28 1 58 &&
          valid 5 ((1644 + n - 58 - 54) / 2) 3 112
        else valid 1 13 (-1) 5 && valid 3 ((3634 - n - 24) / 2) 1 29))) = true := by
  native_decide

/-- The caps at 3574 give the first-row, five-cubic, and four-cubic contradictions. -/
theorem finite_four_cubic_boundary_certificate :
    ([0, 10, 15].all (fun (rich : Int) =>
     let n := 3574
     let available := n - rich / 2
     let (_, partnerCost) := budgets n rich 0
     let nontriplePairs := nontriplePairFloor n 201
     let (smallGroup, slope, lowFamily) :=
       if rich = 0 then (3, 149, 34) else if rich = 10 then (2, 151, 15) else (2, 151, 11)
     let smallBounds := partnerBoundsForGroup smallGroup 37 740 27
     let smallCut := fun step =>
       let upper := smallGroup * n / 16 + 1
       nontripleUnionCut smallBounds n available step 0 37 740 partnerCost nontriplePairs
         0 27 none 0 upper.toNat upper
     let omissions := slope * (partnerCost - 2000 * n) / (10 * (slope - 10)) + 200 * (n - available)
     let regular := omissions - 2 * nontriplePairs
     let deficit := 199 * rich + 1232
     let middleFamily := if rich = 15 then 312 else 415
     let lowDiscount := 2 * (lowFamily - 1)
     let highDiscount := lowDiscount + 2 * (middleFamily - 1)
     let finalCut := fun (cap step : Int) =>
       let (incoming, discount, credit) :=
         if cap = 1 then (1 + regular / lowFamily, 0, if rich = 0 then 30 else 27)
         else if cap = 3 then (if rich = 15 then 3 + regular / middleFamily else 86, lowDiscount, 27)
         else (40, highDiscount, 27)
       let bounds := partnerBoundsForGroup 4 37 740 credit
       let upper := n / 4 + 1
       nontripleUnionCut bounds n available step 3 37 740 partnerCost nontriplePairs
         incoming credit (some (cap - 2)) (discount + n - available) upper.toNat upper
     let validSlope :=
       decide (smallCut (9 * smallGroup) ≤ (if rich = 0 then 546 else 365) ∧
         20 * slope ≤ n - 1 - (smallGroup - 1) * ((n - 19) / 16 - 1)) &&
       (List.range (20 - smallGroup).toNat).all (fun index =>
         let r := smallGroup + Int.ofNat index
         decide (slope * (20 - r) ≤ n - 1 - 180 * r - 2 * (smallGroup - 1)))
     let validInside := [1, 3, 5].all fun cap =>
       let weight := if rich = 0 ∧ cap = 1 then 14 else 20
       decide (14800 + weight * cap ≤ 740 * 19 + weight * slope ∧
         14800 + weight * cap ≤ 740 * 21 + weight)
     validSlope && validInside && decide (finalCut 1 36 ≤ 723) &&
       verifyCubicGroup (finalCut 1 36) n 1 4 &&
       if rich = 15 then
         decide (smallCut 18 ≤ 364 ∧ smallCut 15 ≤ 304 ∧
           middleFamily ≤ (deficit - n - lowDiscount + 1) / 2 ∧ finalCut 3 36 ≤ 722) &&
         (List.range 18).all (fun index =>
           let r := 2 + Int.ofNat index
           decide (slope * (20 - r) ≤ available + 59 - 181 * r)) &&
         verifyCubicGroup (finalCut 3 36) n 3 4 &&
         [1, 3].all (fun cap =>
           decide (2 ≤ finalCut cap 33 ∧ finalCut cap 33 ≤ finalCut cap 36 ∧
             16 * (finalCut cap 36 - 2) + 4 * (finalCut cap 33 - 2) < 4 * (available - 1 - cap)))
       else
         let totalIncoming := regular + 3 * middleFamily
         let smallest := totalIncoming / middleFamily
         let family := (deficit + available - highDiscount + 1) / 2
         let outside := family - 722 - 40
         let usable := family - regular / (41 - 5)
         let repeated := 5 * family / outside
         decide (finalCut 3 36 ≤ 723 ∧ (n - 1 - 3) / 2 = 1785 ∧
           (n - 19) / 16 < middleFamily ∧ 86 < middleFamily - 327 ∧ smallest ≤ 86 ∧
           totalIncoming < (middleFamily - 90) * (87 - smallest) + 90 * smallest ∧
           finalCut 5 36 ≤ 723 ∧ (n - 1 - 5) / 2 = 1784 ∧ (n - 19) / 16 < family ∧
           0 < outside ∧ n - 4 < 5 * outside - 30 ∧ repeated * (185 + 9 * 9 + 2 * 40) < 2 * usable))) = true := by
  native_decide

/-- The four additional points of each strip strengthen the seven boundary sizes. -/
theorem finite_outer_row_boundary_certificate :
    (let pairBounds := partnerBoundsForGroup 2 37 740 27
     (List.range 7).all (fun index =>
      let n := 3567 + Int.ofNat index
      let parity := (n - 1) % 2
      let rebate := if n % 3 = 0 then 2 else 0
      (List.range 109).all (fun rich =>
        if rich = 0 ∨ 10 ≤ rich then
          let deficit := 199 * rich + 1232 + 206 * rebate
          if 6 * n < deficit then true else
            let available := n - rich / 2
            let individual := (n - 19) / 16
            let family := (deficit + parity * available + 5) / 6
            let pairs := (n - 1 - parity - 4) / 2
            decide (1780 < pairs ∧ rich < 120 ∧ (individual - 1) / 2 ≤ 110) &&
            if parity = 0 then
              if individual < family then decide (19 * 91 + 15 < pairs)
              else
                let (_, partnerCost) := budgets n rich rebate
                let upper := n / 8 + 1
                let pairCut := nontripleUnionCut pairBounds n available 18 0 37 740
                  partnerCost (nontriplePairFloor n 200) 0 27 none 0 upper.toNat upper
                decide (9 < family ∧ 1782 ≤ pairs ∧ 110 + 18 * 91 + 15 < pairs ∧ pairCut ≤ 365)
            else
              let family := max family ((deficit + available - 4 * individual + 1) / 2)
              decide (19 * 92 + 15 < pairs ∧ 20 * 89 < (n - 1 - 3) / 2 ∧
                max individual 185 < family ∧ n - 4 < 5 * (family - 370) - 72)
        else true))) = true := by
  native_decide

private def sharedCoverFamilyLimit (n cap pairCut normalLimit exceptionalLimit familyFloor conicPairs firstCommon : Int) : Int :=
  let ordinaryPairs := (normalLimit - 5) / 2
  let exceptionalPairs := (exceptionalLimit - 5) / 2
  let requiredPairs := (n - 1 - cap) / 2
  if requiredPairs ≤ exceptionalPairs + 18 * ordinaryPairs + max 2 conicPairs then n + 1
  else if exceptionalPairs + 19 * ordinaryPairs < requiredPairs then familyFloor
  else if [firstCommon, 18].any (fun common =>
    let sharedPoints := (normalLimit - 2) * common + 2 + exceptionalLimit - normalLimit
    decide (n - 2 * cap - sharedPoints ≤ 9 * (20 - common)^2)) then n + 1
  else
    let smallPairs := (161 + cap - 5) / 2
    let maximumSmall := (List.range (exceptionalPairs + 1).toNat).foldl (fun bound index =>
      let largest := Int.ofNat index
      let following := min (min largest ordinaryPairs) ((pairCut - 2) / 2 - largest)
      let unmarked := min following ((pairCut - 4) / 2 - largest - 1)
      if unmarked < 0 then bound
      else (List.range 20).foldl (fun current index =>
        let small := Int.ofNat index
        let lost := min small 15 * max 0 (unmarked - smallPairs) +
          max 0 (small - 15) * max 0 (following - smallPairs)
        if requiredPairs ≤ largest + 4 * following + 15 * unmarked - lost then
          max current (small + if largest ≤ smallPairs then 1 else 0)
        else current) bound) (-1 : Int)
    if maximumSmall < 0 then familyFloor
    else max familyFloor
      (min (11 + cap + 2 * smallPairs * maximumSmall) (21 + 2 * cap + 9 * maximumSmall^2))

private def verifySmallExceptionalCubic (n parity pairCut partnerCost : Int) : Bool :=
  let slack := partnerCost - 10 * 206 * (n - 206 + 200 + parity)
  let capZero := 206 - slack / 20
  let required := (n - 1) / 2
  decide (partnerCost < 10 * 207 * (n - 207 + 200 + parity)) &&
    (decide (slack < 0) ||
      (decide (parity = 0 ∧ 10 < capZero - 1 - 2 * 96 ∧
        (206 - 5) / 2 + 18 * ((180 - 5) / 2) + 2 < required ∧
        97 + 19 * ((pairCut - 2) / 2 - 97) < required ∧ 158 < n - 206 - 18 * 19 * 9) &&
        [2, 18].all (fun common => decide (178 * common + 28 + 9 * (20 - common)^2 < n))))

private def tightenExceptional (n parity rich partnerCost : Int) (earlier : List Int) : Nat → Int → Int
  | 0, a => a
  | fuel + 1, a =>
    let inside := 10 * a * (n - a + 200 + parity) + 20 * (earlier.map (fun b => max 0 (a - rich / 2 - b))).sum
    if inside ≤ partnerCost then a else tightenExceptional n parity rich partnerCost earlier fuel (a - 1)

private def verifySaturatedSharedCover (n available deficit pairCut individual : Int) : Bool :=
  let cap := 5
  let cubicSize := 185
  let familyFloor := (deficit + available + 5) / 6
  decide (n - 2 * cap = cubicSize + 9 * 19^2 ∧
    161 + cap < 9 * 19 + 1 ∧
    max individual (3 * cubicSize + 10 + cap) < familyFloor ∧
    sharedCoverFamilyLimit n cap pairCut cubicSize cubicSize 10 0 2 ≤ familyFloor)

private def verifyFourOmissionSharedCover (n deficit pairCut individual conicPairs : Int) : Bool :=
  let lowerCaps := ([0, 2] : List Int).map fun cap =>
    sharedCoverFamilyLimit n cap pairCut (180 + cap) (180 + cap) (individual + 1) conicPairs 1 - 1
  let deficitFloor := deficit - 2 * lowerCaps.sum
  let familyFloor := (deficitFloor + 1) / 2
  let exceptions := 4 + 10
  let omittedLimit := 4 * 4
  let feedback := 37 * 206 - 10 * 719
  decide (n - 8 = 184 + 9 * 19^2 ∧ 161 + 4 < 9 * 19 + 1 ∧ 8 < 4 * 3 ∧
    2 * 184 + exceptions < familyFloor ∧
    sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ familyFloor ∧
    2 * 37 < 27 * 4 ∧
    27 * (4 * exceptions + omittedLimit * (omittedLimit - 1)) +
      feedback * omittedLimit < 37 * deficitFloor)

private def verifyRepeatedClassCount : Bool :=
  (List.range 23).all fun b =>
    (List.range 3).all fun d =>
      let repeated := Int.ofNat b
      let defect := Int.ofNat d
      let outside := repeated - 11 - defect
      if 0 ≤ outside ∧ outside ≤ 5 + defect ∧ repeated - 8 ≤ 2 * outside then
        let largestLow := (List.range 3).foldl (fun largest index =>
          let k := Int.ofNat index
          let f := repeated - 11 - k
          if defect ≤ k ∧ 0 ≤ f ∧ f ≤ min (5 + k) (3 + k) then max largest f else largest) (-1 : Int)
        let lowZero := if largestLow < 0 then 0 else
          if 2 * largestLow < repeated - 8 then 1 else repeated / largestLow
        let nonzero := 5 - outside + 3 * defect
        decide ((largestLow < 0 ∨ 2 * largestLow < repeated - 8 ∨
          (0 < largestLow ∧ 2 * largestLow = repeated - 8)) ∧
          (if outside - defect ≤ 3 then lowZero + nonzero < 13 else lowZero + nonzero ≤ 8))
      else true

private def verifyRepeatedSharedCover (n available deficit pairCut individual conicPairs : Int) : Bool :=
  let lowerCaps := ([1, 3] : List Int).map fun cap =>
    sharedCoverFamilyLimit n cap pairCut (180 + cap) (180 + cap) (individual + 1) conicPairs 1 - 1
  let deficitFloor := deficit + available - 2 * lowerCaps.sum
  let familyFloor := (deficitFloor + 1) / 2
  let repeatedLimit := 2 * (5 + 2) + 8
  let feedback := 37 * 207 - 10 * 720
  let raisedFloor := (37 * deficitFloor - 27 * (15 + repeatedLimit * (repeatedLimit - 1))
    - feedback * repeatedLimit + 46) / 47
  verifyRepeatedClassCount &&
    decide (9 * 185 + 15 < familyFloor ∧
      sharedCoverFamilyLimit n 5 pairCut 185 185 10 conicPairs 2 ≤ familyFloor ∧
      12 * 185 + 15 < raisedFloor ∧
      n - 4 < 3 * (raisedFloor - 15) - 2 * 8 * 185 - repeatedLimit * (repeatedLimit - 1))

private structure NearSharingClass where
  effective : Int
  outside : Int
  defect : Int
  correction : Int
  deriving BEq, Inhabited

private def chooseSmall (n k : Int) : Int :=
  if k < 0 ∨ n < k then 0 else
    (List.range k.toNat).foldl (fun value index =>
      let i := Int.ofNat index
      value * (n - i) / (i + 1)) 1

private def outsideCounts (classes : List NearSharingClass) : List (Int × Int) :=
  (List.range 10).map fun index =>
    let outside := Int.ofNat index
    (outside, Int.ofNat (classes.countP (fun c => c.outside == outside)))

private def packedOutsideSets (repeated : Int) (counts : List (Int × Int)) : Bool :=
  counts.all fun (outside, count) =>
    let overlap := 8 - repeated + 2 * outside
    if 1 < count ∧ overlap < outside then
      decide (count * chooseSmall outside (overlap + 1) ≤ chooseSmall repeated (overlap + 1))
    else true

private def nearSharingCapacity (repeated cap smallestShared : Int) (types classes : List NearSharingClass)
    (counts : List (Int × Int)) : List (Int × Int) :=
  let totalRichness := (classes.map (fun c => smallestShared - 180 + c.defect)).sum
  let denominator := Int.ofNat classes.length - 2
  types.flatMap fun c =>
    let count := Int.ofNat (classes.countP (fun d => c == d))
    if count = 0 then [] else
      let partners := totalRichness - (smallestShared - 180 + c.defect)
      let forced := max 1 (max (c.outside - c.effective) ((partners - cap + denominator - 1) / denominator))
      let overlap := 8 - repeated + 2 * c.outside
      let withOutside := (counts.find? (fun t => t.1 == c.outside)).map Prod.snd |>.getD 0
      let lowCount := fun limit =>
        let needed := c.outside - limit
        if limit < forced then 0 else
        if needed ≤ 0 then count else
        if c.effective < needed then 0 else
          let maxMultiplicity := c.effective - needed + 2
          if 0 ≤ overlap ∧ (overlap + 1) * maxMultiplicity + 1 < withOutside then
            if overlap < needed then 0 else
              let subset := overlap - needed + 1
              min count (chooseSmall overlap needed * chooseSmall (repeated - needed) subset /
                chooseSmall (c.outside - needed) subset)
          else count
      let seats := smallestShared + c.defect
      let lowThree := lowCount 3
      if cap = 4 then
        let lowTwo := min lowThree (lowCount 2)
        List.replicate lowTwo.toNat (0, seats) ++
          List.replicate (lowThree - lowTwo).toNat (2, seats) ++
          List.replicate (count - lowThree).toNat (4, seats)
      else
        List.replicate lowThree.toNat (max 0 (2 * forced - cap), seats) ++
          List.replicate (count - lowThree).toNat (max 3 (2 * forced - cap), seats)

private def excludesNearSharingFamily (n deficitFloor cap stripCharge smallestShared repeated : Int)
    (types classes : List NearSharingClass) : Bool :=
  let counts := outsideCounts classes
  if !packedOutsideSets repeated counts then true else
    let capacity := (nearSharingCapacity repeated cap smallestShared types classes counts).mergeSort
      (fun x y => decide (x.1 ≤ y.1))
    let feedback := 37 * (202 + cap) - 10 * stripCharge
    let internal := repeated * (repeated - 1)
    let minimum := max ((deficitFloor + 1) / 2) ((37 * deficitFloor - feedback * repeated + 73) / 74)
    let (excluded, _, _) := capacity.foldl (fun (excluded, precedingStop, attributed) (rate, seats) =>
      let first := max minimum precedingStop
      let last := min n (precedingStop + seats)
      let last := if rate = 0 then last else
        min last (precedingStop + (n - 4 + internal - attributed) / rate)
      let size := if 27 * rate ≤ 74 then last else first
      let pairs := max 0 (attributed + rate * (size - precedingStop) - internal)
      (excluded && decide (last < first ∨ 37 * (2 * size - deficitFloor) < 27 * pairs - feedback * repeated),
        precedingStop + seats, attributed + rate * seats)) (true, cap + 10, (0 : Int))
    excluded

private def checkNearSharingClasses (n deficitFloor cap stripCharge smallestShared repeated : Int)
    (minimumClasses : Nat) (types : Array NearSharingClass) (allTypes : List NearSharingClass) :
    Nat → Nat → Int → Int → Int → List NearSharingClass → Bool
  | 0, _, _, _, _, classes =>
    excludesNearSharingFamily n deficitFloor cap stripCharge smallestShared repeated allTypes classes
  | fuel + 1, start, positive, negative, smallestOutside, classes =>
    (if classes.length < minimumClasses then true else
      excludesNearSharingFamily n deficitFloor cap stripCharge smallestShared repeated allTypes classes) &&
    (List.range (types.size - start)).all fun offset =>
      let index := start + offset
      let c := types[index]!
      if positive < c.correction ∨ negative < -c.correction ∨
          (classes.length ≠ 0 ∧ smallestOutside + c.outside < repeated - 8) then true
      else checkNearSharingClasses n deficitFloor cap stripCharge smallestShared repeated minimumClasses
        types allTypes fuel index (positive - max 0 c.correction) (negative - max 0 (-c.correction))
        (min smallestOutside c.outside) (c :: classes)

private def verifyNearSingleClasses (n deficitFloor cap stripCharge : Int) (minimumClasses : Nat) : Bool :=
  let smallestShared := n - 2 * cap - 9 * 19^2
  let maximumDefect := 180 + cap - smallestShared
  (List.range (9 + 2 * (cap + maximumDefect)).toNat).all fun index =>
    let repeated := Int.ofNat index
    (List.range (maximumDefect + 1).toNat).all fun offset =>
      let omitted := cap - maximumDefect + Int.ofNat offset
      (List.range (cap + 1).toNat).all fun pos =>
        let positive := Int.ofNat pos
        let negative := positive - (n - 1 - omitted - repeated - 20 * 171)
        let minimumNegative := max 0 ((3442 - n - cap + 2 * omitted) / 2)
        if negative < minimumNegative ∨ 2 * maximumDefect < negative then true else
          let types := (List.range (min repeated (cap + maximumDefect) + 1).toNat).flatMap fun out =>
            (List.range (maximumDefect + 1).toNat).filterMap fun gap =>
              let outside := Int.ofNat out
              let defect := Int.ofNat gap
              let effective := defect + omitted - cap
              let correction := smallestShared - 172 + defect - repeated + outside
              let restored := min effective outside
              if 0 ≤ effective ∧ max 0 correction ≤ positive ∧ max 0 (-correction) ≤ negative ∧
                  positive - max 0 correction ≤ cap - outside + restored ∧
                  negative - max 0 (-correction) ≤ effective + restored then
                some { effective, outside, defect, correction : NearSharingClass }
              else none
          checkNearSharingClasses n deficitFloor cap stripCharge smallestShared repeated minimumClasses
            types.toArray types 20 0 positive negative (cap + maximumDefect) []

/-- These integer class profiles violate a pair or charge bound. -/
theorem finite_near_single_class_certificate :
    (verifyNearSingleClasses 3440 3546 5 720 10 &&
      verifyNearSingleClasses 3439 784 4 719 6) = true := by
  native_decide

private def sevenPointCoverTypes (repeated omitted positive negative : Int) : List NearSharingClass :=
  (List.range ((min (repeated - 6) 11 + 1).toNat)).flatMap fun index =>
    let outside := Int.ofNat index
    (List.range 7).filterMap fun index =>
      let defect := Int.ofNat index
      let correction := 7 + defect - repeated + outside
      let effective := defect + omitted - 5
      let restored := min outside effective
      if 0 ≤ effective ∧ max 0 correction ≤ positive ∧ max 0 (-correction) ≤ negative ∧
          positive - max 0 correction ≤ 5 - outside + restored ∧
          negative - max 0 (-correction) ≤ effective + restored then
        some { effective, outside, defect, correction }
      else none

private def sevenPointMinimum (types : List NearSharingClass) (extra plus minus budget : Int) : Int :=
  let width := minus.toNat + 1
  let indices := (List.range ((plus.toNat + 1) * width)).toArray
  let initial := indices.map fun _ => (0 : Int)
  let table := (List.range 17).foldl (fun previous _ => indices.map fun index =>
    let p := Int.ofNat (index / width)
    let q := Int.ofNat (index % width)
    types.foldl (fun best entry =>
      let pos := max 0 entry.correction
      let neg := max 0 (-entry.correction)
      if pos ≤ p ∧ neg ≤ q then
        let size := extra - entry.outside
        let previousIndex := (p - pos).toNat * width + (q - neg).toNat
        min best (size * max 0 (size - 2) + previous[previousIndex]!)
      else best) (budget + 1)) initial
  table[plus.toNat * width + minus.toNat]!

/-- Only three aggregate profiles survive the seven-point cover bound. -/
theorem finite_seven_point_cover_certificate :
    ((List.range 25).all fun index =>
      let repeated := 6 + Int.ofNat index
      let extra := repeated - 6
      let budget := extra * max 0 (extra - 2)
      (List.range 6).all fun omitted => (List.range 6).all fun positive =>
        let negative := Int.ofNat positive - (17 - Int.ofNat omitted - repeated)
        if negative < max 0 (Int.ofNat omitted - 1) ∨ 12 < negative ∨
          (omitted = 5 ∧ negative = 4 ∧
            ((repeated = 14 ∧ positive = 2) ∨ (repeated = 15 ∧ positive = 1) ∨
             (repeated = 16 ∧ positive = 0))) then true else
          let types := sevenPointCoverTypes repeated omitted positive negative
          types.all fun entry =>
            let others := types.filter (fun t =>
              decide (max entry.outside (repeated - 8 - entry.outside) ≤ t.outside))
            let size := extra - entry.outside
            decide (budget < size * max 0 (size - 2) + sevenPointMinimum others extra
              (Int.ofNat positive - max 0 entry.correction) (negative - max 0 (-entry.correction)) budget)) = true := by
  native_decide

private def clusteredCoverBounds (n rich available deficit pairCut individual conicPairs : Int) : Bool :=
  let familyFloor := deficit + available - 2 * (166 + 186)
  let smaller := decide (
    sharedCoverFamilyLimit n 1 pairCut 181 181 (individual + 1) conicPairs 1 ≤ 214 ∧
    sharedCoverFamilyLimit n 3 pairCut 183 183 (individual + 1) conicPairs 2 ≤ 351 ∧
    sharedCoverFamilyLimit n 1 pairCut 181 185 10 conicPairs 1 ≤ 167 ∧
    1978 ≤ (deficit + available - 2 * (213 + 350) + 1) / 2 ∧
    (n - 4) / 2 = 1717 ∧ 5 * 79 + 14 * 88 + 89 < (1717 : Int) ∧
    2 * 13 + 9 * 4^2 ≤ (170 : Int) ∧ 2 * 37 ≤ (27 : Int) * 3 ∧
    37 * 2 * (187 - 186) ≤ (27 : Int) * (3 * (187 - 10) - 72) - (37 * 207 - 7200) * 9 ∧
    4378 + 199 * rich - rich / 2 ≤ familyFloor ∧ n - 6 = 183 + 9 * 19^2 ∧
    19 * 89 + max 2 conicPairs < 1717)
  smaller && (if 15 ≤ rich then decide (2 * n < familyFloor) else
    decide (19 * 90 + max 2 conicPairs < 1716 ∧ 1800 - 9 * (90 - 80) < (1716 : Int) ∧
      183 * 2 + 2 + 9 * 18^2 < n - 10 ∧ 183 * 18 + 2 + 9 * 2^2 < n - 10 ∧
      15 + 8 * 166 < (familyFloor + 1) / 2 ∧ 3 * 185 + 15 + 166 < (familyFloor + 1) / 2) &&
    (if rich = 10 then decide (381 * 8 + 15 < (familyFloor + 1) / 2) else true) &&
    (if rich = 0 then
      (List.range 6).all (fun index =>
        let h := 1 + Int.ofNat index
        decide (381 * h + 15 < (deficit + available - 2 * (h + 1 + 20 * h + 8) + 1) / 2)) &&
      decide (7 + 5 + 17 * 138 < (deficit + available - 2 * (8 + 148) + 1) / 2)
    else true))

/-- The cap bounds and the identical-cover counts at 3,438 points. -/
theorem finite_clustered_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     let n := (3438 : Int)
     (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let deficit := 199 * rich + 1232 + 206 * 2
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich 2
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 6) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         clusteredCoverBounds n rich available deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def heavyOmissionPairLimit (budget : Int) (previous : List (Int × Int)) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
    let degree := 13 - Int.ofNat fuel
    let cost := chooseSmall degree 2
    let withPrevious := (previous.filter (fun t => decide (20 ≤ degree + t.1))).map Prod.snd |>.sum
    (List.range (budget / cost + 1).toNat).foldl (fun best index =>
      let count := Int.ofNat index
      let pairs := count * withPrevious + if 10 ≤ degree then chooseSmall count 2 else 0
      max best (pairs + heavyOmissionPairLimit (budget - count * cost) ((degree, count) :: previous) fuel)) 0

private def verifyCapZeroTwoBounds (n pairCut individual conicPairs capTwoExceptional : Int) : Bool :=
  ([0, 2] : List Int).all fun cap =>
    let normal := 180 + cap
    let required := (n - 1 - cap) / 2
    let bounds := decide ((individual - 5) / 2 + 18 * ((normal - 5) / 2) + max 2 conicPairs < required ∧
      sharedCoverFamilyLimit n cap pairCut normal normal 10 conicPairs 1 ≤ 199 ∧
      sharedCoverFamilyLimit n cap pairCut normal (if cap = 0 then 184 else capTwoExceptional)
        10 conicPairs 1 ≤ (if cap = 0 then 57 else 169))
    bounds && (List.range (individual - 198).toNat).all fun offset =>
      let size := 199 + Int.ofNat offset
      decide ((size - 5) / 2 + 19 * ((pairCut + 3 - size) / 2) < required)
private def verifyCommonIntersectionCover (n deficit pairCut individual conicPairs : Int) : Bool :=
  let firstFloor := (deficit - 4 * 198 + 1) / 2
  let deficitFloor := deficit - 2 * (56 + 184)
  let familyFloor := (deficitFloor + 1) / 2
  let pairs := (n - 5) / 2
  let budget := 8 * chooseSmall 12 2
  let feedback := 37 * 206 - 7190
  let baseWeight := 54 + feedback
  let weighted := baseWeight * budget / 15
  let intersectionLength := (57 : Int)^2
  let retained := n - 8 - 184
  let exceptionalLength := 2 * (intersectionLength - retained) + 4
  let repeatedLimit := 8 + 2 * (4 + intersectionLength - retained)
  verifyCapZeroTwoBounds n pairCut individual conicPairs 183 &&
    decide (individual < firstFloor ∧ 752 ≤ deficitFloor ∧ pairs = 1716 ∧
      19 * 89 + max 2 conicPairs < pairs ∧ 12 * 89 + 8 * 80 < pairs ∧
      7 * 80 + 11 * 89 + 2 * 88 < pairs ∧ 28 + 9 * 6^2 < familyFloor ∧
      184 + 14 < familyFloor ∧
      sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ 470 ∧
      20 * 469 < 37 * deficitFloor - 54 * 10 - feedback - weighted ∧
      165 < retained - 18 * 19 * 9 + 1 ∧
      9 + 4 < retained - 18 * 19 * 9 - repeatedLimit ∧
      60 + exceptionalLength - 1 ≤ 2 * 57 - 3 ∧
      9 + 2 * (184 - 9) + 4 < familyFloor ∧
      27 * (160 * 8 + 28) + 4 * feedback < 34 * familyFloor + 37 * deficitFloor ∧
      184 < n - 3 - intersectionLength) &&
    (List.range 7).all (fun index =>
      let degree := 6 + Int.ofNat index
      let cost := chooseSmall degree 2
      let pairWeight := if degree < 9 then 0 else if degree = 9 then 27 else 54
      let partners := (budget - cost) / chooseSmall (18 - degree) 2
      decide (15 * (baseWeight + pairWeight * partners) ≤ baseWeight * cost))

/-- The cap-four inequalities for the common-intersection argument. -/
theorem finite_common_intersection_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     let n := (3437 : Int)
     (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let deficit := 199 * rich + 1232
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich 0
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 4) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         verifyCommonIntersectionCover n deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def shortNineteenStripBound (n pairCut individual : Int) : Bool :=
  let common := n - 30
  decide (pairCut ≤ 367 ∧ 18 * 91 + 15 < (1709 : Int) ∧
    (individual - 1) / 2 + 18 * 15 < 1709 ∧
    9 * 19^2 < common ∧ individual + 9 * 18^2 < common ∧
    2 + 2 * 182 + 9 * 17^2 < common ∧ 2 + 17 * 182 + 9 * 2^2 < common ∧
    9 * chooseSmall 19 2 < 11 * chooseSmall 18 2)

private def evenCommonIntersectionBound (n rich available deficit pairCut individual conicPairs : Int) : Bool :=
  let short := n == 3432
  let preliminary := (deficit + available - 2 * (213 + 723) - (if short then 100 else 80) + 1) / 2
  let capThreeSlack := 3249 - (n - 6 - 183)
  let feedback := 37 * 207 - (if short then 7100 else 7120)
  let rawFloor := deficit + available - 2 * (213 + 723)
  let familyFloor := (deficit + available - 2 * (213 + 350) + 1) / 2
  let slack := 3249 - (n - 10 - 185)
  let pairs := (n - 6) / 2
  shortNineteenStripBound n pairCut individual &&
    (if short then decide (n - 2 = 181 + 3249 ∧
      19 * 88 + max 2 conicPairs < (n - 2) / 2 ∧ (162 : Int) < 171 + 1 ∧
      (n - 1) - 20 * 171 < 20 - 1 ∧ (181 + 1 + 10 : Int) ≤ 213 ∧
      n - 3 = 180 + 3249 ∧ n - 4 - 20 * 171 < 20 - 3 - 5 ∧
      (183 + 9 * 3^2 + 3 : Int) ≤ 350) else true) &&
    decide (sharedCoverFamilyLimit n 1 pairCut 181 181 214 conicPairs (if short then 2 else 1) ≤ 214 ∧
      sharedCoverFamilyLimit n 3 pairCut 183 183 214 conicPairs 2 ≤ 351 ∧
      19 * 89 + max 2 conicPairs < (n - 4) / 2 ∧ 164 < 171 - capThreeSlack + 1 ∧
      9 + 3 < 171 - capThreeSlack - (8 + 2 * (3 + capThreeSlack)) ∧
      60 + 2 * capThreeSlack + 3 - 1 ≤ 2 * 57 - 3 ∧
      (if short then 180 else 182) ≤ n - 3 - 3249 ∧
      3 + 80 * 9 = (723 : Int) ∧ 1357 ≤ preliminary ∧
      n - 4 < 5 * (preliminary - 370) - 72 ∧ 74 < (135 : Int) ∧
      2 * 37 ≤ 27 * (5 * 351 - 1467) - 4 * feedback ∧
      2794 ≤ rawFloor ∧ 1770 ≤ familyFloor) &&
    (if 20 ≤ rich then decide (n < familyFloor) else
      (if short then decide (slack = 12 ∧ 2 * 166 + 5 + 10 + 185 < familyFloor ∧
        185 + 9 * 3^2 < familyFloor - 2 * 166) else true) &&
      decide (conicPairs ≤ 6 ∧ 18 * 90 + 2 * 6 < pairs ∧ 19 * 90 + 2 < pairs ∧
        18 * 89 + 90 + 6 < pairs ∧ 1800 - 9 * 10 < pairs ∧
        183 * 2 + 2 + 9 * 18^2 < n - 10 ∧ 183 * 18 + 2 + 9 * 2^2 < n - 10 ∧
        8 * 166 + 15 < familyFloor ∧ slack < (if short then 3 else 2) * 6 ∧
        9 + 5 < 171 - slack - (8 + 2 * (5 + slack)) ∧
        185 + 166 + 15 + 166 + 5 < familyFloor ∧ 60 + 2 * slack + 5 - 1 ≤ 2 * 57 - 3 ∧
        27 * (8 * (20 * 9 + 166) + 12) + 4 * feedback < 37 * rawFloor ∧
        (if short then 180 else 182) ≤ n - 3 - 3249))

private def oddCommonIntersectionBound (n deficit pairCut individual conicPairs : Int) : Bool :=
  let deficitFloor := deficit - 2 * (56 + 184)
  let familyFloor := (deficitFloor + 1) / 2
  let slack := 3249 - (n - 8 - 184)
  let feedback := 37 * 206 - 7170
  shortNineteenStripBound n pairCut individual &&
    ([0, 2] : List Int).all (fun cap =>
      let normal := 180 + cap
      let pairs := (n - 1 - cap) / 2
      let limit := if cap = 0 then 57 else 169
      let exceptional := if cap = 0 then 184 else normal
      let firstCommon := if cap = 0 then 1 else 2
      decide ((individual - 5) / 2 + 18 * ((normal - 5) / 2) + max 2 conicPairs < pairs ∧
        sharedCoverFamilyLimit n cap pairCut normal exceptional 10 conicPairs firstCommon ≤ limit) &&
      (List.range (individual - 198).toNat).all (fun offset =>
        let size := 199 + Int.ofNat offset
        decide ((size - 5) / 2 + 19 * ((pairCut + 3 - size) / 2) < pairs))) &&
    decide (n - 4 = 182 + 3249 ∧ individual < (deficit - 4 * 198 - 20 + 1) / 2 ∧
      19 * 89 < (1710 : Int) ∧ 19 * 89 + max 2 conicPairs < (n - 5) / 2 ∧
      sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 < familyFloor ∧
      184 + 14 < familyFloor ∧ 165 < 171 - slack + 1 ∧
      9 + 4 < 171 - slack - (8 + 2 * (4 + slack)) ∧
      60 + 2 * slack + 4 - 1 ≤ 2 * 57 - 3 ∧
      27 * (160 * 9 + 28) + 4 * feedback < 34 * familyFloor + 37 * deficitFloor ∧
      183 ≤ n - 3 - 3249)

/-- The cap estimates at the other sizes from 3,432 through 3,436. -/
theorem finite_short_common_intersection_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     ([3432, 3434, 3435, 3436] : List Int).all fun n => (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let rebate := if n % 3 = 0 then 2 else 0
       let deficit := 199 * rich + 1232 + 206 * rebate
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich rebate
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 4 - rebate) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         let individual := (n - 19) / 16
         if n = 3435 then oddCommonIntersectionBound n deficit pairCut individual conicPairs
         else evenCommonIntersectionBound n rich available deficit pairCut individual conicPairs) = true := by
  native_decide

private def cubicPencilBoundary (n deficit pairCut individual conicPairs : Int) : Bool :=
  let feedback := 37 * 206 - 7150
  let budget := 8 * chooseSmall 10 2
  let baseWeight := 54 + feedback
  let weighted := baseWeight * budget / 10
  let slack := 3249 - (n - 8 - 184)
  let familyFloor := (deficit - 2 * (56 + 184) + 1) / 2
  let smallCase := deficit - 2 * (56 + 9)
  shortNineteenStripBound n pairCut individual &&
    ([0, 2] : List Int).all (fun cap =>
      let normal := 180 + cap
      let pairs := (n - 1 - cap) / 2
      decide ((individual - 5) / 2 + 18 * ((normal - 5) / 2) + max 2 conicPairs < pairs) &&
      (List.range (individual - 198).toNat).all (fun offset =>
        let size := 199 + Int.ofNat offset
        decide ((size - 5) / 2 + 19 * ((pairCut + 3 - size) / 2) < pairs))) &&
    ([(0, 180, 184), (2, 182, 198)] : List (Int × Int × Int)).all (fun (cap, normal, size) =>
      let retained := n - 2 * cap - size
      let loss := 3249 - retained
      decide ((normal - 2) * 2 + 2 + size - normal + 9 * 18^2 < n - 2 * cap ∧
        (normal - 2) * 18 + 2 + size - normal + 9 * 2^2 < n - 2 * cap ∧
        loss < 19 ∧ 57 + 2 * loss + cap - 1 ≤ 111 ∧
        9 + cap < retained - 18 * 171 - loss ∧ 3 * 115 / 18 + 1 ≤ (56 : Int))) &&
    (List.range 6).all (fun index =>
      let degree := 5 + Int.ofNat index
      let cost := chooseSmall degree 2
      let partners := if 2 * degree < 15 then 0 else (budget - cost) / chooseSmall (15 - degree) 2
      decide (10 * (baseWeight + 54 * partners) ≤ baseWeight * cost)) &&
    decide (sharedCoverFamilyLimit n 0 pairCut 180 180 10 conicPairs 1 ≤ 57 ∧
      individual < (deficit - 2 * (198 + 184) - 40 + 1) / 2 ∧
      19 * 89 < (n - 16) / 2 ∧ 19 * 89 + max 2 conicPairs < (n - 5) / 2 ∧
      sharedCoverFamilyLimit n 4 pairCut 182 182 10 conicPairs 2 ≤ 254 ∧ 4 * 253 < deficit - 2 * 56 ∧
      sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ 470 ∧
      7 * 80 + 9 * 89 + 4 * 88 < (n - 5) / 2 ∧
      20 * 469 < 37 * (deficit - 2 * (10 + 184)) - 54 * 10 - feedback - weighted ∧
      slack < 2 * 7 ∧ 165 + 4 + 10 + 184 < familyFloor ∧
      9 + 4 < 171 - slack - (8 + 2 * (4 + slack)) ∧ 60 + 2 * slack + 4 - 1 ≤ 111 ∧
      2 * (165 + 4) + 10 + 184 < (smallCase + 1) / 2 ∧
      27 * 5042 + 7 * feedback < 196 * ((smallCase + 1) / 2) + 37 * smallCase ∧
      27 * 1476 + 4 * feedback < 14 * ((deficit - 2 * 56 + 3) / 4) + 37 * (deficit - 2 * 56) ∧
      184 + 9 * 2^2 < (deficit - 2 * 56 + 3) / 4 - 4 ∧ 181 ≤ n - 3 - 3249)

/-- The pencil and common-intersection bounds at 3,433 points. -/
theorem finite_cubic_pencil_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     let n := (3433 : Int)
     (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let deficit := 199 * rich + 1232
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich 0
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 4) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         cubicPencilBoundary n deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def odd3429OmissionBounds (n deficit exceptionalDeficit exceptionalFloor feedback conicPairs : Int) : Bool :=
  let ordinaryDeficit := deficit - 2 * 56
  let ordinaryFloor := (ordinaryDeficit + 3) / 4
  let ordinarySlack := 3249 - (n - 8 - 182)
  let exceptionalSlack := 3249 - (n - 8 - 184)
  let threeOmissionsFloor := (37 * ordinaryDeficit - 27 * 1126 - 3 * feedback + 39) / 40
  decide (n = 180 + 3249 ∧ 19 * 87 + max 2 conicPairs < (n - 1) / 2 ∧
    352 < ordinaryFloor ∧ 469 < exceptionalFloor ∧ 165 + 4 + 10 + 184 < ordinaryFloor ∧
    162 + 4 < n - 8 - 3249 ∧ 9 + 4 < 171 - 2 * exceptionalSlack ∧
    ordinarySlack = 10 ∧ exceptionalSlack < 2 * 7 ∧ 60 + 2 * exceptionalSlack + 4 - 1 ≤ 111 ∧
    27 * 1522 + 4 * feedback < 14 * ordinaryFloor + 37 * ordinaryDeficit ∧
    27 * (8 * 349 + 4 * 17 + 12) + 4 * feedback < 34 * exceptionalFloor + 37 * exceptionalDeficit ∧
    n - 3 - 180 = 3246 ∧ 9 + 4 < ordinaryFloor - 4 - 184 ∧
    184 + 9 * 4^2 < ordinaryFloor - 12 ∧
    9 < min exceptionalFloor threeOmissionsFloor - 4 - 3 * 184 ∧
    184 + 9 * 6^2 < min exceptionalFloor threeOmissionsFloor - 12)

private def idealMembershipCover (n deficit pairCut individual conicPairs : Int) : Bool :=
  let short := n == 3429
  let feedback := 37 * 206 - 10 * (if short then 711 else 713)
  let exceptionalDeficit := deficit - 2 * (20 + 21)
  let exceptionalFloor := (exceptionalDeficit + 1) / 2
  let ordinaryDeficit := deficit - 2 * 56
  let ordinaryFloor := (ordinaryDeficit + 3) / 4
  let slack := 3249 - (n - 8 - 184)
  let ordinarySlack := 3249 - (n - 8 - 182)
  shortNineteenStripBound n pairCut individual &&
    ([0, 2] : List Int).all (fun cap =>
      let normal := 180 + cap
      let pairs := (n - 1 - cap) / 2
      let retained := n - 2 * cap - 198
      let loss := 3249 - retained
      decide ((individual - 5) / 2 + 18 * ((normal - 5) / 2) + max 2 conicPairs < pairs ∧
        (normal - 2) * 2 + 2 + 198 - normal + 9 * 18^2 < n - 2 * cap ∧
        (normal - 2) * 18 + 2 + 198 - normal + 9 * 2^2 < n - 2 * cap ∧
        loss < 38 ∧ (cap = 0 → loss < 19) ∧ 57 + 2 * loss + cap - 1 ≤ 111 ∧
        9 + cap < retained - 18 * 171 - loss) &&
      (List.range (individual - 198).toNat).all (fun offset =>
        let size := 199 + Int.ofNat offset
        decide ((size - 5) / 2 + 19 * ((pairCut + 3 - size) / 2) < pairs))) &&
    decide (sharedCoverFamilyLimit n 0 pairCut 180 180 10 conicPairs (if short then 2 else 1) ≤ 57 ∧
      individual < (exceptionalDeficit - (if short then 80 else 60) + 1) / 2 ∧
      19 * 89 < (n - 16) / 2 ∧ 19 * 89 + max 2 conicPairs < (n - 5) / 2 ∧
      sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ 470 ∧
      sharedCoverFamilyLimit n 4 pairCut 182 182 10 conicPairs 2 ≤ (if short then 353 else 254)) &&
    (if short then odd3429OmissionBounds n deficit exceptionalDeficit exceptionalFloor feedback conicPairs else
      decide (469 < exceptionalFloor ∧
      27 * (4 * 368 + 72) + 9 * feedback < 34 * exceptionalFloor + 37 * exceptionalDeficit ∧
      165 + 4 + 10 + 184 < exceptionalFloor ∧
      27 * (12 * 349 + 8 * 17 + 30) + 6 * feedback < 142 * exceptionalFloor + 37 * exceptionalDeficit ∧
      253 < ordinaryFloor ∧ 184 + 9 * 2^2 < ordinaryFloor - 12 ∧
      (162 + 4 : Int) < 174 ∧ 9 + 4 < 171 - 2 * slack ∧
      ordinarySlack + 1 + 9 < 20 ∧ 184 + 4 + 10 < ordinaryFloor ∧
      slack < 2 * 7 ∧ 60 + 2 * slack + 4 - 1 ≤ 111 ∧
      27 * 1508 + 4 * feedback < 14 * ordinaryFloor + 37 * ordinaryDeficit ∧
      n - 3 - 180 = 3248 ∧ (2 * 4 : Int) < 3 * 3))

/-- The odd ideal-membership and final-cover estimates at 3,429 and 3,431 points. -/
theorem finite_ideal_membership_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     ([3429, 3431] : List Int).all fun n => (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let rebate := if n = 3429 then 2 else 0
       let deficit := 199 * rich + 1232 + 206 * rebate
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let (_, partnerCost) := budgets n rich rebate
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n (n - rich / 2) 18 0 37 701
           partnerCost (n - 4 - rebate) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         idealMembershipCover n deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def oddPencilCover (n rich deficit pairCut individual conicPairs : Int) : Bool :=
  let exceptionalFloor := (deficit - 2 * (21 + 21) + 1) / 2
  let ordinaryDeficit := deficit - 2 * 101
  let ordinaryFloor := (ordinaryDeficit + 3) / 4
  let smallSlack := 3249 - (n - 8 - 182)
  let largeSlack := 3249 - (n - 8 - 184)
  let size182Floor := (deficit - 2 * 21 + 3) / 4
  let feedback := 37 * 206 - 7050
  let refinedDeficit := deficit - 2 * 40
  let familyFloor := (refinedDeficit + 3) / 4
  let familyLimit := 400 - 19 + 4
  let chargeFeedback := 88 * 206 - 5 * (n - 1)
  let refinedFloor := (List.range 3).foldl (fun lower _ =>
    let classLimit := (404 - lower) / 19
    if classLimit < 1 then lower else
      max lower ((88 * refinedDeficit - 83 * (80 * classLimit + 26) - 2 * chargeFeedback + 185) / 186))
    familyFloor
  shortNineteenStripBound n pairCut individual &&
    ([0, 2] : List Int).all (fun cap =>
      let normal := 180 + cap
      let pairs := (n - 1 - cap) / 2
      let retained := n - 2 * cap - 200
      let loss := 3249 - retained
      decide ((individual - 5) / 2 + 18 * ((normal - 5) / 2) + max 2 conicPairs < pairs ∧
        (normal - 2) * 2 + 2 + 200 - normal + 9 * 18^2 < n - 2 * cap ∧
        (normal - 2) * 18 + 2 + 200 - normal + 9 * 2^2 < n - 2 * cap ∧
        loss < 38 ∧ 57 + 2 * loss + cap - 1 ≤ 111 ∧ 9 + cap < retained - 18 * 171 - loss) &&
      (List.range (individual - 200).toNat).all (fun offset =>
        let size := 201 + Int.ofNat offset
        decide ((size - 5) / 2 + 19 * ((pairCut + 3 - size) / 2) < pairs))) &&
    decide (sharedCoverFamilyLimit n 0 pairCut 180 180 10 conicPairs 2 ≤ 102 ∧
      19 * 87 + max 2 conicPairs < (n - 1) / 2 ∧
      individual < exceptionalFloor - 70 ∧ 19 * 89 < (n - 16) / 2 ∧
      19 * 89 + max 2 conicPairs < (n - 5) / 2 ∧
      sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ 470 ∧
      sharedCoverFamilyLimit n 4 pairCut 182 182 10 conicPairs 2 ≤ 353 ∧
      sharedCoverFamilyLimit n 4 pairCut 180 180 10 conicPairs 2 ≤ 173 ∧
      469 < exceptionalFloor ∧ 400 + 4 + largeSlack / 10 < exceptionalFloor ∧
      172 < ordinaryFloor ∧ 184 + 10 + 4 + smallSlack / 10 < ordinaryFloor ∧
      162 + 4 < n - 8 - 3249 ∧ 9 + 4 < 171 - 2 * largeSlack ∧
      60 + 2 * largeSlack + 4 - 1 ≤ 111 ∧ 57 + 2 * largeSlack + 4 - 1 ≤ 111 ∧
      (0 < rich → 400 + 4 + smallSlack / 10 < ordinaryFloor) ∧
      2 * (10 + 4) + 9 * 5^2 < size182Floor ∧ 2 * 352 < deficit - 2 * 21 - 24 ∧
      (n - 3) / 2 = 6 * 80 + 14 * 88 ∧ (405 - ordinaryFloor) / 19 ≤ 7 ∧
      27 * 1202 + 4 * feedback < 14 * ordinaryFloor + 37 * ordinaryDeficit ∧
      3249 - (n - 3 - 180) < 7 ∧
      20 * 5 + 4 < familyFloor ∧ 20 * 7 + 4 < familyFloor ∧
      124 + 4 < (refinedDeficit + 1) / 2 - familyLimit ∧
      20 * (2 * familyLimit) + 27 * 766 + 3 * feedback < 37 * refinedDeficit ∧
      familyLimit < refinedFloor)

/-- The shared-cubic pencil and strip-charge estimates at 3,427 points. -/
theorem finite_odd_pencil_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     let n := (3427 : Int)
     (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let deficit := 199 * rich + 1232
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let (_, partnerCost) := budgets n rich 0
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n (n - rich / 2) 18 0 37 701
           partnerCost (n - 4) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         oddPencilCover n rich deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def evenPencilCover (n rich available deficit pairCut individual conicPairs : Int) : Bool :=
  let smallFamilyLimit := fun cap =>
    let size := 180 + cap
    let slack := 3249 - (n - 2 * cap - size)
    let pencilLimit := 20 + slack / 19
    let noSingle := sharedCoverFamilyLimit n cap pairCut size size (individual + 1) conicPairs 2
    max (noSingle - 1) (20 * pencilLimit + cap + slack / 10)
  let familyDeficit := deficit + available - 2 * (smallFamilyLimit 1 + smallFamilyLimit 3)
  let preliminary := (familyDeficit - (if n = 3426 then 120 else 100) + 1) / 2
  let familyFloor := (familyDeficit + 1) / 2
  let pairs := (n - 6) / 2
  let slack := 3249 - (n - 10 - 185)
  let pencilLimit := 20 + slack / 19
  shortNineteenStripBound n pairCut individual &&
    ([1, 3] : List Int).all (fun cap =>
      let size := 180 + cap
      let loss := 3249 - (n - 2 * cap - size)
      decide (19 * ((size - 5) / 2) + max 2 conicPairs < (n - 1 - cap) / 2 ∧
        162 + cap < n - 2 * cap - 3249 ∧ 9 + cap < 171 - 2 * loss ∧
        60 + 2 * loss + cap - 1 ≤ 111 ∧ 57 + 2 * loss + cap - 1 ≤ 111)) &&
    decide (individual < preliminary ∧ n - 4 < 5 * (preliminary - 370) - 72 ∧
      90 + 18 * 89 < (n - 17) / 2) &&
    (if 20 ≤ rich then decide (n < familyFloor) else
      decide (conicPairs ≤ 6 ∧ 18 * 90 + 2 * 6 < pairs ∧ 90 + 18 * 89 + 2 < pairs ∧
        18 * 89 + 90 + 6 < pairs ∧ 90 + 19 * 89 - 9 * 9 < pairs ∧
        183 * 2 + 2 + 9 * 18^2 < n - 10 ∧ 183 * 18 + 2 + 9 * 2^2 < n - 10 ∧
        8 * 166 + 15 < familyFloor ∧ 166 * (slack / 6) + 5 + 10 + 185 < familyFloor ∧
        9 + 5 < 171 - 2 * slack ∧ 57 + 2 * slack + 5 - 1 ≤ 111 ∧
        20 * pencilLimit + 166 * (slack / 6) + 5 < familyFloor))

/-- The even shared-cubic pencil estimates at 3,426 and 3,428 points. -/
theorem finite_even_pencil_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     ([3426, 3428] : List Int).all fun n => (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let rebate := if n = 3426 then 2 else 0
       let deficit := 199 * rich + 1232 + 206 * rebate
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich rebate
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 4 - rebate) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         evenPencilCover n rich available deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def evenIdealMembershipCover (n rich available deficit pairCut individual conicPairs : Int) : Bool :=
  let capOneSlack := 3249 - (n - 2 - 181)
  let capThreeSlack := 3249 - (n - 6 - 183)
  let rawFloor := deficit + available - 2 * (361 + 723)
  let preliminary := (rawFloor - 120 + 1) / 2
  let feedback := 37 * 207 - 7080
  let familyFloor := (deficit + available - 2 * (361 + 350) + 1) / 2
  let pairs := (n - 6) / 2
  let slack := 3249 - (n - 10 - 185)
  shortNineteenStripBound n pairCut individual &&
    decide (sharedCoverFamilyLimit n 1 pairCut 181 181 214 conicPairs 2 ≤ 214 ∧
      sharedCoverFamilyLimit n 3 pairCut 183 183 214 conicPairs 2 ≤ 351 ∧
      19 * 88 + max 2 conicPairs < (n - 2) / 2 ∧ 19 * 89 + max 2 conicPairs < (n - 4) / 2 ∧
      162 < 171 - capOneSlack + 1 ∧ capThreeSlack + 1 + 9 < 20 ∧
      162 + 1 < n - 2 - 3249 ∧ 162 + 3 < n - 6 - 3249 ∧
      9 + 3 < 171 - 2 * capThreeSlack ∧
      60 + 2 * capOneSlack + 1 - 1 ≤ 111 ∧ 60 + 2 * capThreeSlack + 3 - 1 ≤ 111 ∧
      n - 1 - 180 = 3249 ∧ n - 3 - 180 = 3247 ∧
      (183 + 9 * 2^2 : Int) < 351 - 3 ∧ ((3 * 180 + 18) / 2 : Int) < 351 - 3 ∧
      individual < preliminary ∧ n - 4 < 5 * (preliminary - 370) - 72 ∧
      90 + 18 * 89 < (n - 17) / 2 ∧ (74 : Int) < 135 ∧
      2 * 37 ≤ 27 * (5 * 351 - 1467) - 4 * feedback) &&
    (if 20 ≤ rich then decide (n < familyFloor) else
      decide (conicPairs ≤ 6 ∧ 18 * 90 + 2 * 6 < pairs ∧ 90 + 18 * 89 + 2 < pairs ∧
        18 * 89 + 90 + 6 < pairs ∧ 1800 - 9 * 10 < pairs ∧
        183 * 2 + 2 + 9 * 18^2 < n - 10 ∧ 183 * 18 + 2 + 9 * 2^2 < n - 10 ∧
        8 * 166 + 15 < familyFloor ∧ slack < 3 * 6 ∧
        162 + 5 < n - 10 - 3249 ∧ 9 + 5 < 171 - 2 * slack ∧
        60 + 2 * slack + 5 - 1 ≤ 111 ∧ 8 ≤ n - 3249 + 12 - 185 ∧
        27 * (16 * 517 + 56) + 8 * feedback < 223 * familyFloor + 37 * rawFloor ∧
        27 * (8 * 351 + 12) + 4 * feedback < 7 * familyFloor + 37 * rawFloor ∧
        166 + 5 + 10 + 185 < familyFloor ∧
        9 < familyFloor - 3 * 185 ∧ 185 + 9 * 2^2 < familyFloor - 10))

/-- The ideal-membership and omission estimates at 3,430 points. -/
theorem finite_even_ideal_membership_cover_certificate :
    (let bounds := partnerBoundsForGroup 2 37 701 27
     let n := (3430 : Int)
     (List.range 109).all fun index =>
       let rich := Int.ofNat index
       let deficit := 199 * rich + 1232
       if (rich ≠ 0 ∧ rich < 10) ∨ 6 * n < deficit then true else
         let available := n - rich / 2
         let (_, partnerCost) := budgets n rich 0
         let upper := n / 8 + 1
         let pairCut := nontripleUnionCut bounds n available 18 0 37 701
           partnerCost (n - 4) 0 27 none 0 upper.toNat upper
         let conicPairs := (List.range 16).foldl (fun best index =>
           let k := Int.ofNat index
           if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max best k else best) 0
         evenIdealMembershipCover n rich available deficit pairCut ((n - 19) / 16) conicPairs) = true := by
  native_decide

private def verifyNearFourOmissionCover (n deficit pairCut individual conicPairs heavyPairs : Int) : Bool :=
  let firstFloor := (deficit - 4 * 198 + 1) / 2
  let deficitFloor := deficit - 2 * (56 + 168)
  let required := (n - 5) / 2
  let feedback := 37 * 206 - 7190
  verifyCapZeroTwoBounds n pairCut individual conicPairs 184 && decide (individual < firstFloor ∧ 784 ≤ deficitFloor ∧
    184 + 14 < (784 + 1) / 2 ∧ 19 * 89 + max 2 conicPairs < required ∧
    required = 13 * 89 + 7 * 80 ∧ 12 * 89 + 8 * 80 < required ∧
    28 + 9 * 6^2 < (784 + 1) / 2 ∧
    sharedCoverFamilyLimit n 4 pairCut 184 184 10 conicPairs 2 ≤ 470 ∧
    184 + 9 * 4^2 < (784 + 1) / 2 - 8 ∧
    (74 - 54) * 469 < 37 * 784 - 54 * (10 + heavyPairs) - feedback * 30)

private def verifyNearSaturatedSharedCover (n available deficit pairCut individual conicPairs : Int) : Bool :=
  let lowerCaps := ([1, 3] : List Int).map fun cap =>
    sharedCoverFamilyLimit n cap pairCut (180 + cap) (180 + cap) (individual + 1) conicPairs 1 - 1
  let deficitFloor := deficit + available - 2 * lowerCaps.sum
  let familyFloor := (3546 + 1) / 2
  decide (3546 ≤ deficitFloor ∧ 9 * 185 + 15 < familyFloor ∧
    161 + 5 < 9 * 19 + 1 - 4 ∧
    sharedCoverFamilyLimit n 5 pairCut 185 185 10 conicPairs 2 ≤ familyFloor)

/-- At these sizes, a shared cubic forces at least nineteen common components. -/
theorem finite_shared_cover_certificate :
    (let mainBounds := partnerBoundsForGroup 2 37 740 27
     let shortBounds := partnerBoundsForGroup 2 37 701 27
     let heavyPairs := heavyOmissionPairLimit (8 * chooseSmall 13 2) [] 7 + 29
     (List.range 128).all (fun index =>
      let n := 3439 + Int.ofNat index
      let parity := (n - 1) % 2
      let rebate := if n % 3 = 0 then 2 else 0
      (List.range 109).all (fun rich =>
        if rich = 0 ∨ 10 ≤ rich then
          let deficit := 199 * rich + 1232 + 206 * rebate
          if 6 * n < deficit then true else
            let available := n - rich / 2
            let (_, partnerCost) := budgets n rich rebate
            let upper := n / 8 + 1
            let short := n < 3464
            let bounds := if short then shortBounds else mainBounds
            let stripCharge := if short then 701 else 740
            let pairBudget := if short then n - 4 - rebate else nontriplePairFloor n (200 + parity)
            let pairCut := nontripleUnionCut bounds n available 18 0 37 stripCharge
              partnerCost pairBudget 0 27 none 0 upper.toNat upper
            let individual := (n - 19) / 16
            let initial := if short ∧ rich = 0 then 205 else individual
            let conicPairs := if short then
              (List.range 16).foldl (fun bound index =>
                let k := Int.ofNat index
                if 6 ≤ k ∧ k * (k - 1) / 2 ≤ rich then max bound k else bound) 0
              else 15
            let caps := [parity, parity + 2, parity + 4]
            let closes := fun (firstLarge : Option Int) =>
              let (closed, _, _) := caps.foldl (fun (closed, a, earlier) cap =>
                if closed then (true, a, earlier) else
                  let lower := (deficit + (cap - 4) * (if cap < 4 then n else available) - 2 * earlier.sum + 1) / 2
                  if cap < firstLarge.getD cap then
                    (decide (9 < lower), a, 9 :: earlier)
                  else
                    let exceptional := if short then tightenExceptional n parity rich partnerCost earlier a.toNat a else a
                    let normal := 180 + firstLarge.getD cap
                    let family := min
                      (sharedCoverFamilyLimit n cap pairCut normal (max normal exceptional) 10 conicPairs 1)
                      (sharedCoverFamilyLimit n cap pairCut normal (max normal (min exceptional (180 + cap)))
                        (exceptional + 1) conicPairs 1)
                    (decide (family ≤ max (if firstLarge.isSome then 10 else lower) lower),
                      exceptional, (family - 1) :: earlier)) (false, initial, ([] : List Int))
              closed
            (if short ∧ rich = 0 ∧ 3440 ≤ n then verifySmallExceptionalCubic n parity pairCut partnerCost else true) &&
              (if n = 3439 then
                verifyNearFourOmissionCover n deficit pairCut individual conicPairs heavyPairs
              else if n = 3440 ∧ rich ≤ 15 then
                verifyNearSaturatedSharedCover n available deficit pairCut individual conicPairs
              else if n = 3441 then
                verifyFourOmissionSharedCover n deficit pairCut individual conicPairs
              else if n = 3442 ∧ rich ≤ 15 then
                verifyRepeatedSharedCover n available deficit pairCut individual conicPairs
              else if n = 3444 ∧ rich < 15 then
                verifySaturatedSharedCover n available deficit pairCut individual
              else if n < 3452 then
                decide (6 * 9 < deficit + parity * available) && caps.all (fun cap => closes (some cap))
              else closes none)
        else true))) = true := by
  native_decide

/-- The other cubic and mixed calculations cover the sizes below the affine quartet bound. -/
theorem finite_final_pivot_certificate :
    (let tables := fun credit => (List.range 15).toArray.map fun index =>
       if 4 ≤ index then partnerBoundsForGroup (Int.ofNat index) 37 740 credit
       else default
     let boundTables := tables 27
     let splitTables := tables 0
     (List.range 237).all (fun index =>
      let n := 3574 + (Int.ofNat index)
      (List.range 109).all (fun rich =>
        if (n = 3574 ∧ 20 ≤ rich) ∨ (rich = 0 ∧ 3577 < n) ∨
          (3574 < n ∧ 10 ≤ rich ∧ (n ≠ 3576 ∨ rich ≠ 10)) then
          verifyFinalPivotCase boundTables splitTables n rich else true))) = true := by
  native_decide

/-- A large component from the low-charge branch must contain most of the points. -/
theorem cubic_majority_of_cover (n a rich richPoints : Int) (hn : 3426 ≤ n)
    (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints) (hshare : 2 * richPoints ≤ rich)
    (ha : n - richPoints - 18 ≤ 16 * a)
    (hpairs : 10 * (a * (n - a)) ≤ 2060 * n - 2020 * rich - 12320)
    (hbranch : n - richPoints + 96 ≤ 16 * a ∨
      10 * (a * (n - a)) + 960 * a ≤ 2060 * n - 2020 * rich - 12320) : 6 * n < 7 * a := by
  by_cases h : 6 * n < 7 * a
  · exact h
  · let s := n - richPoints
    have hs : 2 * n - rich ≤ 2 * s := by dsimp [s]; omega
    have hbase := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ 15 * n by omega)
    have hscale : (15 * n) * (2 * s) = 2 * (s * (15 * n)) := by grind
    have hconstant : 51465 * (2 * n - rich) ≤ (15 * n) * (2 * n - rich) + 514500 := by
      by_cases hbasecase : n ≤ 3430
      · have hweight := Int.mul_le_mul_of_nonneg_right (show 51465 ≤ 15 * n + 75 by omega)
          (show 0 ≤ 2 * n - rich by omega)
        have hsplit : (15 * n + 75) * (2 * n - rich) =
            (15 * n) * (2 * n - rich) + 75 * (2 * n - rich) := by grind
        omega
      · have hweight := Int.mul_le_mul_of_nonneg_right (show 51465 ≤ 15 * n by omega)
          (show 0 ≤ 2 * n - rich by omega)
        omega
    have hpair (t : Int) (ht : t ≤ 16 * a)
        (ht1 : 0 ≤ 16 * n - t - 16 * a) : t * (16 * n - t) ≤ 256 * (a * (n - a)) := by
      have hprod := Int.mul_nonneg (show 0 ≤ 16 * a - t by omega) ht1
      have heq : 256 * (a * (n - a)) - t * (16 * n - t) =
         (16 * a - t) * (16 * n - t - 16 * a) := by grind
      omega
    rcases hbranch with hfast | hcharged
    · have hlarge : s + 96 ≤ 16 * a := by dsimp [s]; exact hfast
      have hbound := hpair (s + 96) hlarge (by dsimp [s]; omega)
      have hmul := Int.mul_le_mul_of_nonneg_left (show 15 * n - 96 ≤ 16 * n - (s + 96) by
        dsimp [s]; omega) (show 0 ≤ s + 96 by omega)
      have hexp : (s + 96) * (15 * n - 96) = s * (15 * n) + 1440 * n - 96 * s - 9216 := by grind
      dsimp [s] at *
      omega
    · have hbound := hpair (s - 18) (by dsimp [s]; exact ha) (by dsimp [s]; omega)
      have hmul := Int.mul_le_mul_of_nonneg_left (show 15 * n + 18 ≤ 16 * n - (s - 18) by
        dsimp [s]; omega) (show 0 ≤ s - 18 by omega)
      have hexp : (s - 18) * (15 * n + 18) = s * (15 * n) + 18 * s - 270 * n - 324 := by grind
      have ha' : 16 * a ≥ s - 18 := by dsimp [s]; exact ha
      omega

theorem cubic_tail (n a : Int) (hn : 3426 ≤ n) (hlarge : 6 * n < 7 * a)
    (hpairs : a * (n - a) ≤ 206 * n) :
    n - a ≤ 240 ∧ n - 9 * (n - a + 1) ≥ 36 := by
  have hbound : n - a ≤ 240 := by
    by_cases h : n - a ≤ 240
    · exact h
    · have h0 := Int.mul_lt_mul_of_pos_right (show 6 * n < 7 * a by omega) (show 0 < n - a by omega)
      rw [Int.mul_assoc, Int.mul_assoc] at h0
      have hmul := Int.mul_le_mul_of_nonneg_left
        (show 241 ≤ n - a by omega) (show 0 ≤ n by omega)
      have hgap := Int.mul_le_mul_of_nonneg_left (show 7 * (206 : Int) ≤ 6 * 241 by omega)
        (show 0 ≤ n by omega)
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

/-- The conic uses at most six partners per strip, bounded by the seven-partner charge. -/
theorem conic_tail (n a richPoints rich : Int) (hn : 3426 ≤ n)
    (ha : n - richPoints - 18 ≤ 16 * a) (hhigh : 24 * a ≤ 13 * n)
    (hrich0 : 0 ≤ rich) (hrich : rich ≤ n) (hpoints0 : 0 ≤ richPoints)
    (hpoints : 12 * richPoints ≤ 5 * n) (hshare : 2 * richPoints ≤ rich)
    (hpairs : 10 * (a * (n - a - richPoints)) ≤ 1980 * n - 1920 * rich) : False := by
  let available := n - richPoints
  have hroom : 16 * a ≤ 15 * available := by dsimp [available]; omega
  have hlarge : available - 18 ≤ 16 * a := by dsimp [available]; omega
  have hprod := Int.mul_nonneg (show 0 ≤ 16 * a - available + 18 by omega)
    (show 0 ≤ 15 * available + 18 - 16 * a by omega)
  have hfactor : 256 * (a * (n - a - richPoints)) - (available - 18) * (15 * available + 18) =
      (16 * a - available + 18) * (15 * available + 18 - 16 * a) := by dsimp [available]; grind
  have hsquare : 0 ≤ (n - 20 * richPoints) * (n - 20 * richPoints) := by
    by_cases h : 0 ≤ n - 20 * richPoints
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have heq : 400 * (available * available) - n * (399 * n - 760 * richPoints) =
      (n - 20 * richPoints) * (n - 20 * richPoints) := by dsimp [available]; grind
  have hmul := Int.mul_le_mul_of_nonneg_left
    (show 399 * n - 380 * rich ≤ 399 * n - 760 * richPoints by omega) (show 0 ≤ n by omega)
  have hscale := Int.mul_le_mul_of_nonneg_right (show 51390 ≤ 15 * n by omega)
    (show 0 ≤ 399 * n - 380 * rich by omega)
  have hnormal : (15 * n) * (399 * n - 380 * rich) = 15 * (n * (399 * n - 380 * rich)) := by grind
  have hsplit : (available - 18) * (15 * available + 18) =
      15 * (available * available) - 270 * available + 18 * (available - 18) := by grind
  have hroom' : 18 ≤ available ∧ available ≤ n := by dsimp [available]; omega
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

/-- On a cyclic set of twice an odd size, an opposite-order involution composed
with the half-turn fixes two distinct residue classes. -/
theorem conic_opposite_orders (half reflection : Int) (hhalf : 0 < half) (hodd : half % 2 = 1)
    (hreflection : reflection % 2 = 1) :
    ∃ i j : Int, 0 < j - i ∧ j - i < 2 * half ∧
      reflection + half - i = i ∧ reflection + half - j = j - 2 * half := by
  let i := (reflection + half) / 2
  refine ⟨i, i + half, ?_, ?_, ?_, ?_⟩ <;> dsimp [i] <;> omega

/-- At even size, each point has an odd number of partners left outside three-point lines. -/
theorem even_vertex_uncovered_partner (n triples unused : Int)
    (heven : n % 2 = 0) (hunused : 0 ≤ unused) (hcount : 2 * triples + unused = n - 1) :
    1 ≤ unused := by omega

/-- Pair budgets on opposite sides of a conic give two bounds irrespective of its size modulo four. -/
theorem conic_pair_upper (allPairs conicPairs crossPairs requiredEndpoints slots total twoOn oneOn off
    offCap unusedOutside : Int)
    (hcount : total = twoOn + oneOn + off)
    (hcap : twoOn ≤ min conicPairs slots) (hoff : off ≤ offCap)
    (hcross : 2 * (twoOn + oneOn) ≤ crossPairs)
    (hpairs : 3 * total + conicPairs - twoOn + unusedOutside = allPairs)
    (hparity : requiredEndpoints ≤ 2 * unusedOutside) :
    total ≤ crossPairs / 2 + offCap ∧
    3 * total ≤ allPairs - conicPairs + min conicPairs slots - (requiredEndpoints + 1) / 2 := by omega

/-- Odd conic size: a one-conic triple uses a non-full projection, up to the
at most two full pairs when the conic size is one modulo four. -/
theorem odd_conic_upper (allPairs conicPairs requiredEndpoints slots total twoOn oneOn off
    offCap unusedOutside deficit fullPairs : Int)
    (hcount : total = twoOn + oneOn + off) (hdeficit : deficit = slots - twoOn)
    (hmixed : oneOn ≤ 3 * deficit + fullPairs) (hoff : off ≤ offCap)
    (hpairs : 3 * total + conicPairs - twoOn + unusedOutside = allPairs)
    (hparity : requiredEndpoints ≤ 2 * unusedOutside) :
    7 * total ≤ 2 * (allPairs - conicPairs - (requiredEndpoints + 1) / 2) + 3 * slots + offCap + fullPairs := by
  omega

/-- Eleven conic points exclude a 58-triple arrangement at size twenty. -/
theorem twenty_eleven_conic_upper (total twoOn oneOn off unusedOutside ordinaryOutside : Int)
    (hcount : total = twoOn + oneOn + off)
    (hmixed : oneOn ≤ 3 * (45 - twoOn))
    (hoffPairs : 3 * off + ordinaryOutside ≤ 36) (hordinary : 54 ≤ 13 * ordinaryOutside)
    (hpairs : 3 * total + 55 - twoOn + unusedOutside = 190)
    (hparity : 9 ≤ 2 * unusedOutside) : total ≤ 57 := by
  have hoff : off ≤ 10 := by omega
  have hbound := odd_conic_upper 190 55 9 45 total twoOn oneOn off 10 unusedOutside
    (45 - twoOn) 0 hcount rfl (by omega) hoff hpairs hparity
  omega

/-- A sufficiently large conic component leaves a quadratic number of its chords uncovered. -/
theorem large_conic_component_upper (n m threshold total twoOn unusedConic unusedOutside : Int)
    (hthreshold : 0 ≤ threshold) (hm : threshold ≤ m) (hn : m ≤ n)
    (hfactor : 0 ≤ 2 * threshold - n - 1) (houtside : 0 ≤ unusedOutside)
    (hmatched : twoOn ≤ (n - m) * (m / 2))
    (hconic : 2 * (twoOn + unusedConic) = m * (m - 1))
    (hpairs : 2 * (3 * total + unusedConic + unusedOutside) = n * (n - 1)) :
    6 * total ≤ n * (n - 1) - threshold * (2 * threshold - n - 1) := by
  have htwice := Int.mul_le_mul_of_nonneg_left (show 2 * (m / 2) ≤ m by omega)
    (show 0 ≤ n - m by omega)
  have hnorm : (n - m) * (2 * (m / 2)) = 2 * ((n - m) * (m / 2)) := by grind
  have hresidual : m * (m - 1) - (n - m) * m = m * (2 * m - n - 1) := by grind
  have hmin := Int.le_trans (Int.mul_le_mul_of_nonneg_right hm hfactor)
    (Int.mul_le_mul_of_nonneg_left (show 2 * threshold - n - 1 ≤ 2 * m - n - 1 by omega)
      (show 0 ≤ m by omega))
  omega

theorem twenty_at_least_twelve_conic_upper (m total twoOn unusedConic unusedOutside : Int)
    (hm : 12 ≤ m) (hn : m ≤ 20) (houtside : 0 ≤ unusedOutside)
    (hmatched : twoOn ≤ (20 - m) * (m / 2))
    (hconic : 2 * (twoOn + unusedConic) = m * (m - 1))
    (hpairs : 3 * total + unusedConic + unusedOutside = 190) : total ≤ 57 := by
  have h := large_conic_component_upper 20 m 12 total twoOn unusedConic unusedOutside
    (by decide) hm hn (by decide) houtside hmatched hconic (by omega)
  omega

/-- The same conic split reaches the formula at size twenty-one with twelve conic points. -/
theorem twenty_one_twelve_conic_upper (total twoOn oneOn off ordinaryOutside : Int)
    (hcount : total = twoOn + oneOn + off) (hcross : 2 * (twoOn + oneOn) ≤ 108)
    (hoffPairs : 3 * off + ordinaryOutside ≤ 36) (hordinary : 54 ≤ 13 * ordinaryOutside) :
    total ≤ 64 := by omega

/-- The other odd residue uses up to two full pairs, still reaching the formula
at size twenty-three with thirteen conic points. -/
theorem twenty_three_thirteen_conic_upper (total twoOn oneOn off unusedOutside ordinaryOutside : Int)
    (hcount : total = twoOn + oneOn + off) (hmixed : oneOn ≤ 3 * (60 - twoOn) + 2)
    (hoffPairs : 3 * off + ordinaryOutside ≤ 45) (hordinary : 60 ≤ 13 * ordinaryOutside)
    (hpairs : 3 * total + 78 - twoOn + unusedOutside = 253)
    (hparity : 0 ≤ unusedOutside) : total ≤ 77 := by
  have hoff : off ≤ 13 := by omega
  have hbound := odd_conic_upper 253 78 0 60 total twoOn oneOn off 13 unusedOutside
    (60 - twoOn) 2 hcount rfl hmixed hoff hpairs (by omega)
  omega

/-- The larger conic branches near size twenty need only the uncovered chord count. -/
theorem near_twenty_larger_conic_upper (n m total twoOn unusedConic unusedOutside : Int)
    (hsize : (n = 21 ∧ 13 ≤ m) ∨ (n = 22 ∧ 13 ≤ m) ∨ (n = 23 ∧ 14 ≤ m)) (hn : m ≤ n)
    (houtside : 0 ≤ unusedOutside) (hmatched : twoOn ≤ (n - m) * (m / 2))
    (hconic : 2 * (twoOn + unusedConic) = m * (m - 1))
    (hpairs : 2 * (3 * total + unusedConic + unusedOutside) = n * (n - 1)) :
    total ≤ (n * (n - 3)) / 6 + 1 := by
  rcases hsize with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · have h := large_conic_component_upper 21 m 13 total twoOn unusedConic unusedOutside
      (by decide) hm hn (by decide) houtside hmatched hconic hpairs
    omega
  · have h := large_conic_component_upper 22 m 13 total twoOn unusedConic unusedOutside
      (by decide) hm hn (by decide) houtside hmatched hconic hpairs
    omega
  · have h := large_conic_component_upper 23 m 14 total twoOn unusedConic unusedOutside
      (by decide) hm hn (by decide) houtside hmatched hconic hpairs
    omega

/-- Positive ordinary degrees on nineteen cubic points are at least two.
The resulting lower bound for omitted endpoint weights opens a translation gap. -/
theorem nineteen_cubic_translation_gap (delta s edges zeros represented omitted : Int)
    (hs : s ≤ 9) (hedges : edges ≤ 3 * s - 3) (hzeros : zeros ≤ 19 - 2 * s)
    (hrepresented : delta * (19 - delta) ≤ represented)
    (homitted : 6 * delta - 4 * zeros ≤ omitted)
    (hweights : represented + omitted = 38 + 4 * edges) :
    delta ≤ 8 ∨ 17 ≤ delta := by
  have hquadratic : delta * (25 - delta) = delta * (19 - delta) + 6 * delta := by grind
  by_cases hlow : delta ≤ 8
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hprod := Int.mul_nonneg (show 0 ≤ delta - 9 by omega) (show 0 ≤ 16 - delta by omega)
  have hmin : delta * (25 - delta) = 144 + (delta - 9) * (16 - delta) := by grind
  omega

/-- The pair failures would be too numerous if the anchor coset were not closed. -/
theorem nineteen_cubic_anchor_closed (inside outside failures : Int)
    (hsize : inside + outside = 19) (hanchor : 14 * outside ≤ failures) (hmax : failures ≤ 67) :
    failures < inside * (inside - outside) := by
  have hinside : 15 ≤ inside := by omega
  have hgap : 11 ≤ inside - outside := by omega
  have hprod := Int.le_trans (Int.mul_le_mul_of_nonneg_right hinside (show 0 ≤ 11 by decide))
    (Int.mul_le_mul_of_nonneg_left hgap (show 0 ≤ inside by omega))
  omega

/-- Failures across the coset leave room for at most two exterior points. -/
theorem nineteen_cubic_coset (inside outside failures : Int)
    (hsize : inside + outside = 19)
    (hanchor : 14 * outside ≤ failures) (hmax : failures ≤ 67)
    (hcross : 2 * outside * (inside - outside) ≤ failures) : outside ≤ 2 := by
  have hfour : outside ≤ 4 := by omega
  apply Classical.byContradiction
  intro htwo
  have hcases : outside = 3 ∨ outside = 4 := by omega
  rcases hcases with rfl | rfl <;> omega

/-- Averaging translations and counting failed pairs restrict the number of holes. -/
theorem nineteen_cubic_holes (inside outside holes failures : Int)
    (hout : 0 ≤ outside) (houtmax : outside ≤ 2) (hholes : 0 ≤ holes)
    (hsize : inside + outside = 19) (hmax : failures ≤ 67)
    (haverage : inside * holes ≤ 8 * (inside + holes))
    (hfailures : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures) :
    (outside = 2 → holes = 0) ∧ (outside = 1 → holes ≤ 2) ∧
      (outside = 0 → holes ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    apply Classical.byContradiction
    intro hzero
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 1 by omega) (show 0 ≤ 16 - holes by omega)
    have hmin : holes * (17 - holes) = 16 + (holes - 1) * (16 - holes) := by grind
    omega
  · intro h
    subst outside
    have hi : inside = 18 := by omega
    subst inside
    apply Classical.byContradiction
    intro htwo
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 3 by omega) (show 0 ≤ 15 - holes by omega)
    have hmin : holes * (18 - holes) = 45 + (holes - 3) * (15 - holes) := by grind
    omega
  · intro h
    subst outside
    have hi : inside = 19 := by omega
    subst inside
    apply Classical.byContradiction
    intro hfour
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 5 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (19 - holes) = 70 + (holes - 5) * (14 - holes) := by grind
    omega

/-- Even a full coset of seventeen or a nearly full coset of eighteen is too small. -/
theorem nineteen_cubic_no_exterior (outside holes triples : Int)
    (houtside : 0 ≤ outside ∧ outside ≤ 2) (hholes : 0 ≤ holes)
    (hthr : 49 ≤ triples) (htwo : outside = 2 → triples ≤ 41)
    (hone : outside = 1 → holes ≤ 2 ∧
      2 * triples ≤ 2 * (((18 + holes) * (15 + holes)) / 6 + 1) - 13 * holes) :
    outside = 0 := by
  apply Classical.byContradiction
  intro hzero
  by_cases h2 : outside = 2
  · have h := htwo h2
    omega
  rcases hone (by omega) with ⟨hcap, hcount⟩
  have hcases : holes = 0 ∨ holes = 1 ∨ holes = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

/-- The size-22 and size-23 cosets have too many points completing their diagonals. -/
theorem nineteen_cubic_diagonals (holes failures diagonals flexes : Int)
    (hholes : holes ≤ 4) (hflexes : flexes ≤ 3)
    (hfailures : holes * (19 - holes) ≤ failures)
    (hmax : failures ≤ 67 - 3 * diagonals + 2 * flexes)
    (hthree : holes = 3 → 13 ≤ diagonals) (hfour : holes = 4 → 15 ≤ diagonals) :
    holes ≤ 2 := by
  apply Classical.byContradiction
  intro htwo
  have hcases : holes = 3 ∨ holes = 4 := by omega
  rcases hcases with h | h
  · have hb := hthree h
    subst holes
    omega
  · have hb := hfour h
    subst holes
    omega

/-- The tangent bound and the cost of deleting coset points rule out 58 triples. -/
theorem twenty_nineteen_cubic_upper (holes internal throughOutside total : Int)
    (hholes : 0 ≤ holes ∧ holes ≤ 2) (houtside : throughOutside ≤ 6 + holes)
    (htotal : total ≤ internal + throughOutside) (hfull : internal ≤ 51)
    (hone : holes = 1 → internal ≤ 50) (htwo : holes = 2 → internal ≤ 47) : total ≤ 57 := by
  by_cases h0 : holes = 0
  · omega
  by_cases h1 : holes = 1
  · have h := hone h1
    omega
  have h := htwo (by omega)
  omega

/-- On eighteen cubic points every omitted endpoint has weight at least two. -/
theorem eighteen_cubic_translation_gap (delta edges represented omitted : Int)
    (hedges : edges ≤ 18) (hrepresented : delta * (18 - delta) ≤ represented)
    (homitted : 4 * delta ≤ omitted) (hweights : represented + omitted = 36 + 4 * edges) :
    delta ≤ 7 ∨ 15 ≤ delta := by
  by_cases hlow : delta ≤ 7
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hprod := Int.mul_nonneg (show 0 ≤ delta - 8 by omega) (show 0 ≤ 14 - delta by omega)
  have hmin : delta * (18 - delta) + 4 * delta = 112 + (delta - 8) * (14 - delta) := by grind
  omega

/-- A nonclosed coset causes too many failures, as do two or more exterior points. -/
theorem eighteen_cubic_anchor (inside outside failures : Int)
    (hsize : inside + outside = 18) (hanchor : 12 * outside ≤ failures) (hmax : failures ≤ 54) :
    failures < inside * (inside - outside) ∧
      (2 * outside * (inside - outside) ≤ failures → outside ≤ 1) := by
  have hinside : 14 ≤ inside := by omega
  have hgap : 10 ≤ inside - outside := by omega
  constructor
  · have hprod := Int.le_trans (Int.mul_le_mul_of_nonneg_right hinside (show 0 ≤ 10 by decide))
      (Int.mul_le_mul_of_nonneg_left hgap (show 0 ≤ inside by omega))
    omega
  · intro hcross
    apply Classical.byContradiction
    intro hmany
    have hcases : outside = 2 ∨ outside = 3 ∨ outside = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega

/-- A cubic subset with 45 triples has no exterior points or holes in its anchor coset. -/
theorem eighteen_cubic_full_coset (inside outside holes failures triples diagonals flexes : Int)
    (houtside : 0 ≤ outside ∧ outside ≤ 1) (hholes : 0 ≤ holes)
    (hsize : inside + outside = 18) (hmax : failures ≤ 54)
    (haverage : inside * holes ≤ 7 * (inside + holes))
    (hfailures : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures)
    (htriples : 45 ≤ triples) (hflexes : flexes ≤ 3)
    (hdiagonals : outside = 0 → holes = 3 → 15 ≤ diagonals ∧
      failures ≤ 54 - 3 * diagonals + 2 * flexes)
    (hexterior : outside = 1 → holes ≤ 1 → triples ≤ 40)
    (hdeletion : outside = 0 → 1 ≤ holes → holes ≤ 2 →
      2 * triples ≤ 2 * (((18 + holes) * (15 + holes)) / 6 + 1) - 13 * holes) :
    outside = 0 ∧ holes = 0 := by
  have hout : outside = 0 := by
    apply Classical.byContradiction
    intro hne
    have h1 : outside = 1 := by omega
    have hcap := hexterior h1
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    have hlarge : 2 ≤ holes := by omega
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 2 by omega) (show 0 ≤ 15 - holes by omega)
    have hmin : holes * (17 - holes) = 30 + (holes - 2) * (15 - holes) := by grind
    omega
  refine ⟨hout, ?_⟩
  have hd := hdiagonals hout
  have ht := hdeletion hout
  subst outside
  have hi : inside = 18 := by omega
  subst inside
  have hcap : holes ≤ 3 := by
    apply Classical.byContradiction
    intro hmany
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 4 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (18 - holes) = 56 + (holes - 4) * (14 - holes) := by grind
    omega
  have hcases : holes = 0 ∨ holes = 1 ∨ holes = 2 ∨ holes = 3 := by omega
  rcases hcases with h | h | h | h
  · exact h
  · have hbound := ht (by omega) (by omega)
    subst holes
    omega
  · have hbound := ht (by omega) (by omega)
    subst holes
    omega
  · rcases hd h with ⟨hb, hbound⟩
    subst holes
    omega

/-- At size twenty, a surviving eighteen-point cubic subset has 40 to 44 triples. -/
theorem twenty_eighteen_cubic_remaining (internal first second connector total : Int)
    (hconnector : 0 ≤ connector ∧ connector ≤ 1)
    (hfirst : 2 * first ≤ 18 - connector) (hsecond : 2 * second ≤ 18 - connector)
    (htotal : total ≤ internal + first + second + connector) (htarget : 58 ≤ total)
    (hdense : 45 ≤ internal → total ≤ 57) : 40 ≤ internal ∧ internal ≤ 44 := by
  have hcap : internal ≤ 44 := by
    by_cases h : 45 ≤ internal
    · have hbound := hdense h
      omega
    · omega
  constructor
  · by_cases h : connector = 0
    · omega
    · obtain ⟨hmin, hmax⟩ := hconnector
      have hone : connector = 1 := by omega
      subst connector
      omega
  · exact hcap

/-- The stabilizer divisibilities remove the losses that the cubic quadratic allows. -/
theorem eighteen_cubic_stabilizer_gap (loss stabilizer failures : Int)
    (hsize : stabilizer ∣ 18) (hloss : stabilizer ∣ loss)
    (hdiv : stabilizer * stabilizer ∣ failures) (hmax : failures ≤ 42)
    (hbudget : loss * (18 - loss) + 2 * (loss - stabilizer) ≤ 2 * failures)
    (hquadratic : loss * (20 - loss) ≤ 96) : loss ≤ 6 ∨ 14 ≤ loss := by
  by_cases hlow : loss ≤ 6
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hcentral : ¬ (9 ≤ loss ∧ loss ≤ 11) := by
    intro ⟨hmin, hmax⟩
    have hprod := Int.mul_nonneg (show 0 ≤ loss - 9 by omega) (show 0 ≤ 11 - loss by omega)
    have hidentity : loss * (20 - loss) = 99 + (loss - 9) * (11 - loss) := by grind
    omega
  have hcases : loss = 7 ∨ loss = 8 ∨ loss = 12 ∨ loss = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h21 : stabilizer ∣ 21 := Int.dvd_trans hloss (by decide : (7 : Int) ∣ 21)
    have h3 : stabilizer ∣ 3 := Int.dvd_sub h21 hsize
    have h6 : stabilizer ∣ 6 := Int.dvd_trans h3 (by decide : (3 : Int) ∣ 6)
    have h1 : stabilizer ∣ 1 := Int.dvd_sub hloss h6
    have hcap := Int.le_of_dvd (by decide : (0 : Int) < 1) h1
    omega
  · have h16 : stabilizer ∣ 16 := Int.dvd_trans hloss (by decide : (8 : Int) ∣ 16)
    have h2 : stabilizer ∣ 2 := Int.dvd_sub hsize h16
    have hcap := Int.le_of_dvd (by decide : (0 : Int) < 2) h2
    omega
  · have h6 : stabilizer ∣ 6 := Int.dvd_sub hsize hloss
    have hcap := Int.le_of_dvd (by decide : (0 : Int) < 6) h6
    have hstab : stabilizer = 6 := by omega
    have hf : failures = 42 := by omega
    rw [hstab, hf] at hdiv
    exact (by decide : ¬ ((6 : Int) * 6 ∣ 42)) hdiv
  · have h91 : stabilizer ∣ 91 := Int.dvd_trans hloss (by decide : (13 : Int) ∣ 91)
    have h90 : stabilizer ∣ 90 := Int.dvd_trans hsize (by decide : (18 : Int) ∣ 90)
    have h1 : stabilizer ∣ 1 := Int.dvd_sub h91 h90
    have hcap := Int.le_of_dvd (by decide : (0 : Int) < 1) h1
    omega

/-- Above the tangent cutoff an eighteen-point cubic set lies in one coset with at most two holes. -/
theorem eighteen_cubic_tangent_holes (inside outside holes failures triples tangents : Int)
    (hout : 0 ≤ outside ∧ outside ≤ 1) (hholes : 0 ≤ holes)
    (hsize : inside + outside = 18) (hmax : failures ≤ 42)
    (haverage : inside * holes ≤ 6 * (inside + holes))
    (hfailures : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures)
    (htangentCount : 138 ≤ 3 * triples + tangents)
    (hexterior : outside = 1 → holes = 0 → triples ≤ 40 ∧ tangents ≤ 17) :
    outside = 0 ∧ holes ≤ 2 := by
  have hzero : outside = 0 := by
    apply Classical.byContradiction
    intro hne
    have h1 : outside = 1 := by omega
    have hbound := hexterior h1
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    have hpositive : 1 ≤ holes := by omega
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 1 by omega) (show 0 ≤ 16 - holes by omega)
    have hmin : holes * (17 - holes) = 16 + (holes - 1) * (16 - holes) := by grind
    omega
  refine ⟨hzero, ?_⟩
  subst outside
  have hi : inside = 18 := by omega
  subst inside
  apply Classical.byContradiction
  intro hmany
  have hprod := Int.mul_nonneg (show 0 ≤ holes - 3 by omega) (show 0 ≤ 15 - holes by omega)
  have hmin : holes * (18 - holes) = 45 + (holes - 3) * (15 - holes) := by grind
  omega

/-- For a doubling kernel of size four, its image bounds both external tangent matchings. -/
theorem twenty_two_holes_large_kernel (triples degreeSum shared imageHoles gain total : Int)
    (hshared : shared ≤ 1)
    (hdegrees : degreeSum ≤ 2 + 4 * imageHoles)
    (htriples : 2 * triples = 76 + degreeSum + 2 * shared)
    (hgain : gain ≤ 2 * (5 - imageHoles) + 5) (htotal : total ≤ triples + gain) : total ≤ 55 := by
  omega

/-- A doubling kernel of size two leaves only the two highest gain cases. -/
theorem twenty_two_holes_small_kernel (triples tangents degreeSum shared chordGain tangentGain
    connector total : Int)
    (hshared : 0 ≤ shared ∧ shared ≤ 1) (hdegrees : degreeSum ≤ 6)
    (htriples : 2 * triples = 76 + degreeSum + 2 * shared)
    (htangents : tangents = 20 - degreeSum - shared)
    (htangentCount : 138 ≤ 3 * triples + tangents)
    (hchords : chordGain ≤ 4) (hconnector : connector ≤ 1)
    (htotal : total ≤ triples + chordGain + tangentGain + connector) (htarget : 58 ≤ total) :
    shared = 1 ∧ ((triples = 41 ∧ 12 ≤ tangentGain) ∨ (triples = 42 ∧ 11 ≤ tangentGain)) := by
  omega

/-- With 44 triples and five tangents, the stabilizer has size at most two. -/
theorem eighteen_five_tangent_stabilizer (stabilizer flexes failures : Int)
    (hpositive : 1 ≤ stabilizer) (hflexes : 0 ≤ flexes ∧ flexes ≤ 3)
    (hcount : failures = 45 - flexes) (hsize : stabilizer ∣ 18)
    (hdiagonal : stabilizer ∣ 5 + flexes) (hdiv : stabilizer * stabilizer ∣ failures) :
    stabilizer ≤ 2 := by
  have hsq := Int.le_of_dvd (show 0 < failures by omega) hdiv
  have hcap : stabilizer ≤ 6 := by
    apply Classical.byContradiction
    intro hlarge
    have hmin : 7 ≤ stabilizer := by omega
    have hprod := Int.le_trans (Int.mul_le_mul_of_nonneg_right hmin (by decide : (0 : Int) ≤ 7))
      (Int.mul_le_mul_of_nonneg_left hmin (show 0 ≤ stabilizer by omega))
    omega
  by_cases hsmall : stabilizer ≤ 2
  · exact hsmall
  have hcases : stabilizer = 3 ∨ stabilizer = 4 ∨ stabilizer = 5 ∨ stabilizer = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

/-- A middle loss is impossible, and either adjacent loss forces a long list of unit discrepancies. -/
theorem eighteen_five_tangent_gap (loss stabilizer failures : Int)
    (hpositive : 1 ≤ stabilizer) (hcap : stabilizer ≤ 2) (hmax : failures ≤ 45)
    (hdiv : stabilizer ∣ loss)
    (hbudget : loss * (18 - loss) + 2 * (loss - stabilizer) ≤ 2 * failures) :
    (loss ≤ 7 ∨ 13 ≤ loss) ∧
      (loss = 7 ∨ loss = 13 → stabilizer = 1 ∧ 2 * failures - loss * (18 - loss) ≤ 2 * loss - 1) := by
  constructor
  · by_cases hlow : loss ≤ 7
    · exact Or.inl hlow
    right
    apply Classical.byContradiction
    intro hhigh
    have hprod := Int.mul_nonneg (show 0 ≤ loss - 8 by omega) (show 0 ≤ 12 - loss by omega)
    have hmin : loss * (18 - loss) + 2 * (loss - 2) = 92 + (loss - 8) * (12 - loss) := by grind
    omega
  · intro hedge
    have hodd : ¬ (2 : Int) ∣ loss := by
      rcases hedge with rfl | rfl <;> decide
    have hstab : stabilizer = 1 := by
      by_cases htwo : stabilizer = 2
      · exact False.elim (hodd (htwo ▸ hdiv))
      · omega
    refine ⟨hstab, ?_⟩
    rcases hedge with rfl | rfl <;> omega

/-- The unit discrepancies bound the number outside the closed coset, even when the gap is only five wide. -/
theorem eighteen_five_tangent_exterior (outside failures : Int)
    (hanchor : 5 * outside + 6 ≤ failures) (hmax : failures ≤ 45)
    (hcross : 2 * outside * (18 - 2 * outside) ≤ failures) : outside ≤ 1 := by
  apply Classical.byContradiction
  intro hlarge
  have hprod := Int.mul_nonneg (show 0 ≤ outside - 2 by omega) (show 0 ≤ 7 - outside by omega)
  have hmin : 2 * outside * (18 - 2 * outside) = 56 + 4 * ((outside - 2) * (7 - outside)) := by grind
  omega

/-- Averaging leaves at most three holes, and any exterior point requires a full coset. -/
theorem eighteen_five_tangent_holes (inside outside holes failures : Int)
    (hout : 0 ≤ outside ∧ outside ≤ 1) (hholes : 0 ≤ holes)
    (hsize : inside + outside = 18) (hmax : failures ≤ 45)
    (haverage : inside * holes ≤ 7 * (inside + holes))
    (hfailures : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures) :
    (outside = 1 → holes = 0) ∧ (outside = 0 → holes ≤ 3) := by
  constructor
  · intro h
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    apply Classical.byContradiction
    intro hne
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 1 by omega) (show 0 ≤ 16 - holes by omega)
    have hmin : holes * (17 - holes) = 16 + (holes - 1) * (16 - holes) := by grind
    omega
  · intro h
    subst outside
    have hi : inside = 18 := by omega
    subst inside
    apply Classical.byContradiction
    intro hlarge
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 4 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (18 - holes) = 56 + (holes - 4) * (14 - holes) := by grind
    omega

/-- Two deletions leaving 44 triples force nine ordinary tangents. -/
theorem twenty_two_holes_forty_four (tangents degreeSum shared : Int)
    (hshared : shared ≤ 1) (hdegrees : degreeSum ≤ 10)
    (htriples : 88 = 76 + degreeSum + 2 * shared) (htangents : tangents = 20 - degreeSum - shared) :
    tangents = 9 := by
  omega

/-- The low-tangent 44-triple branch needs at least five distinct missing completions. -/
theorem twenty_forty_four_completion_support (tangentGain chordGain missing connector total : Int)
    (htangents : tangentGain ≤ 4) (hchords : chordGain ≤ 2 * missing) (hconnector : connector ≤ 1)
    (htotal : total ≤ 44 + tangentGain + chordGain + connector) (htarget : 58 ≤ total) :
    9 ≤ chordGain ∧ 5 ≤ missing := by
  omega

/-- Two exterior matchings leave enough incidences to force many positive weights. -/
theorem eighteen_cubic_matching_degrees (triples ordinary excess high matched connector : Int)
    (hordinary : ordinary = 153 - 3 * triples) (hexcess : excess = 144 - 3 * triples)
    (htarget : 58 ≤ triples + matched + connector) (hconnector : connector ≤ 1)
    (hremaining : 2 * excess - high + connector ≤ 2 * (ordinary - matched)) :
    97 - 2 * triples ≤ high := by
  omega

/-- Weight lost by omitting positive vertices excludes all middle losses, except two at 43 triples. -/
theorem eighteen_cubic_weighted_gap (triples high loss : Int)
    (htriples : 43 ≤ triples ∧ triples ≤ 44) (hhigh : 97 - 2 * triples ≤ high)
    (hweight : (18 - loss) * ((loss + 1) / 2 - 4) + 2 * high ≤ 288 - 6 * triples) :
    loss ≤ 8 ∨ 17 ≤ loss ∨ (triples = 43 ∧ high = 11 ∧ (loss = 10 ∨ loss = 16)) := by
  by_cases hlow : loss ≤ 8
  · exact Or.inl hlow
  right
  by_cases hhighloss : 17 ≤ loss
  · exact Or.inl hhighloss
  right
  have hcases : loss = 9 ∨ loss = 10 ∨ loss = 11 ∨ loss = 12 ∨ loss = 13 ∨ loss = 14 ∨
      loss = 15 ∨ loss = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The two exceptional losses use the entire weight budget. -/
theorem eighteen_cubic_weighted_equality (loss representedHigh omittedHigh representedWeight omittedWeight : Int)
    (hloss : loss = 10 ∨ loss = 16) (hrepresented : representedHigh ≤ 2 * (18 - loss))
    (hhighCount : representedHigh + omittedHigh = 22) (homitted : omittedHigh ≤ omittedWeight)
    (hweight : (18 - loss) * ((loss + 1) / 2 - 2) ≤ representedWeight)
    (hweightCount : representedWeight + omittedWeight = 30) :
    representedHigh = 2 * (18 - loss) ∧ omittedHigh = omittedWeight ∧
      representedWeight = (18 - loss) * ((loss + 1) / 2 - 2) := by
  rcases hloss with rfl | rfl <;> omega

/-- Four exterior points already suffice to force closure, and cross failures leave at most two. -/
theorem eighteen_cubic_weighted_anchor (inside outside failures : Int)
    (hsize : inside + outside = 18) (houtside : outside ≤ 4) (hfailure : failures ≤ 66) :
    failures < inside * (inside - outside) ∧
      (2 * outside * (inside - outside) ≤ failures → outside ≤ 2) := by
  constructor
  · have hinside : 14 ≤ inside := by omega
    have hgap : 10 ≤ inside - outside := by omega
    have hprod := Int.le_trans (Int.mul_le_mul_of_nonneg_right hinside (by decide : (0 : Int) ≤ 10))
      (Int.mul_le_mul_of_nonneg_left hgap (show 0 ≤ inside by omega))
    omega
  · intro hcross
    by_cases h : outside ≤ 2
    · exact h
    have hcases : outside = 3 ∨ outside = 4 := by omega
    rcases hcases with rfl | rfl <;> omega

/-- Counting completions both from the anchor and by intersection bounds every hole branch. -/
theorem eighteen_cubic_weighted_holes (inside outside holes failures : Int)
    (hsize : inside + outside = 18) (hholes : 0 ≤ holes) (hmax : failures ≤ 66)
    (hanchor : 2 * outside * (inside - outside) + holes * (inside - 12) ≤ failures)
    (hintersection : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures) :
    (outside = 2 → holes = 0) ∧ (outside = 1 → holes ≤ 2) ∧
      (outside = 0 → holes ≤ 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hout
    subst outside
    have hi : inside = 16 := by omega
    subst inside
    apply Classical.byContradiction
    intro hne
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 1 by omega) (show 0 ≤ 15 - holes by omega)
    have hmin : holes * (16 - holes) = 15 + (holes - 1) * (15 - holes) := by grind
    omega
  · intro hout
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    apply Classical.byContradiction
    intro hlarge
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 3 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (17 - holes) = 42 + (holes - 3) * (14 - holes) := by grind
    omega
  · intro hout
    subst outside
    have hi : inside = 18 := by omega
    subst inside
    apply Classical.byContradiction
    intro hlarge
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 6 by omega) (show 0 ≤ 12 - holes by omega)
    have hmin : holes * (18 - holes) = 72 + (holes - 6) * (12 - holes) := by grind
    omega

/-- The smaller doubling fibers in size 21, 22 and 23 rule out three to five holes. -/
theorem eighteen_cubic_weighted_diagonals (holes failures diagonals flexes : Int)
    (hholes : holes ≤ 5) (hflexes : flexes ≤ 3) (hcount : holes * (18 - holes) ≤ failures)
    (hmax : failures ≤ 66 - 3 * diagonals + 2 * flexes)
    (hthree : holes = 3 → 15 ≤ diagonals) (hfour : holes = 4 → 10 ≤ diagonals)
    (hfive : holes = 5 → 13 ≤ diagonals) : holes ≤ 2 := by
  by_cases h : holes ≤ 2
  · exact h
  have hcases : holes = 3 ∨ holes = 4 ∨ holes = 5 := by omega
  rcases hcases with heq | heq | heq
  · have hd := hthree heq
    subst holes
    omega
  · have hd := hfour heq
    subst holes
    omega
  · have hd := hfive heq
    subst holes
    omega

/-- Keeping 43 triples after two deletions of a size-twenty coset needs degree sum at least eight. -/
theorem twenty_two_holes_high_degree (triples degreeSum shared : Int)
    (hshared : shared ≤ 1) (htriples : 43 ≤ triples)
    (hcount : 2 * triples = 76 + degreeSum + 2 * shared) : 8 ≤ degreeSum := by
  omega

/-- The weight budget at 42 triples excludes losses eleven through fifteen. -/
theorem eighteen_cubic_forty_two_gap (vertices loss : Int) (hvertices : 13 ≤ vertices)
    (hbudget : (18 - loss) * ((loss + 1) / 2 - 4) + 2 * vertices ≤ 36) :
    loss ≤ 10 ∨ 16 ≤ loss := by
  by_cases hlow : loss ≤ 10
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hcases : loss = 11 ∨ loss = 12 ∨ loss = 13 ∨ loss = 14 ∨ loss = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

/-- A represented pair charges excess above weight two to its slack and zero endpoints. -/
theorem eighteen_cubic_pair_excess (first second : Int)
    (hfirst : 0 ≤ first) (hsecond : 0 ≤ second) (hsum : 3 ≤ first + second) :
    max (first - 2) 0 + max (second - 2) 0 ≤
      first + second - 3 + (if first = 0 then 1 else 0) + (if second = 0 then 1 else 0) := by
  by_cases h1 : first = 0 <;> by_cases h2 : second = 0 <;> simp only [h1, h2, ite_true, ite_false] <;> omega

/-- Loss nine or ten cannot pay for the excess required by a pair of difference loss sixteen. -/
theorem eighteen_cubic_forty_two_disjoint_losses (loss high excess representedShort omittedHigh
    omittedWeight representedWeight : Int)
    (hloss : loss = 9 ∨ loss = 10) (hhigh : 13 ≤ high)
    (hcount : omittedHigh = 2 * high - 2 * (18 - loss) + representedShort)
    (hweights : representedWeight + omittedWeight = 36)
    (hcharge : 2 * excess ≤ representedWeight - 3 * (18 - loss) + representedShort +
      omittedWeight - omittedHigh) : excess ≤ 1 := by
  rcases hloss with rfl | rfl <;> omega

/-- In the 42-triple case an anchor with at most five exterior points yields a closed coset. -/
theorem eighteen_cubic_forty_two_anchor (inside outside failures : Int)
    (hsize : inside + outside = 18) (houtside : outside ≤ 5) (hmax : failures ≤ 72) :
    failures < inside * (inside - outside) ∧
      (2 * outside * (inside - outside) ≤ failures → outside ≤ 3) := by
  constructor
  · have hinside : 13 ≤ inside := by omega
    have hgap : 8 ≤ inside - outside := by omega
    have hprod := Int.le_trans (Int.mul_le_mul_of_nonneg_right hinside (by decide : (0 : Int) ≤ 8))
      (Int.mul_le_mul_of_nonneg_left hgap (show 0 ≤ inside by omega))
    omega
  · intro hcross
    by_cases h : outside ≤ 3
    · exact h
    have hcases : outside = 4 ∨ outside = 5 := by omega
    rcases hcases with rfl | rfl <;> omega

/-- Two lower bounds for missing completions reduce the possible hole counts. -/
theorem eighteen_cubic_forty_two_holes (inside outside holes failures : Int)
    (hsize : inside + outside = 18) (hholes : 0 ≤ holes) (hmax : failures ≤ 72)
    (hanchor : 2 * outside * (inside - outside) + holes * (inside - 12) ≤ failures)
    (hintersection : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures) :
    (outside = 3 → holes = 0) ∧ (outside = 2 → holes ≤ 1) ∧ (outside = 1 → holes ≤ 2) ∧
      (outside = 0 → holes ≤ 6 ∨ holes = 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hout
    subst outside
    have hi : inside = 15 := by omega
    subst inside
    omega
  · intro hout
    subst outside
    have hi : inside = 16 := by omega
    subst inside
    apply Classical.byContradiction
    intro hlarge
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 2 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (16 - holes) = 28 + (holes - 2) * (14 - holes) := by grind
    omega
  · intro hout
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    apply Classical.byContradiction
    intro hlarge
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 3 by omega) (show 0 ≤ 14 - holes by omega)
    have hmin : holes * (17 - holes) = 42 + (holes - 3) * (14 - holes) := by grind
    omega
  · intro hout
    subst outside
    have hi : inside = 18 := by omega
    subst inside
    by_cases h : holes ≤ 6
    · exact Or.inl h
    right
    apply Classical.byContradiction
    intro hne
    have hprod := Int.mul_nonneg (show 0 ≤ holes - 7 by omega) (show 0 ≤ 11 - holes by omega)
    have hmin : holes * (18 - holes) = 77 + (holes - 7) * (11 - holes) := by grind
    omega

/-- The diagonal count eliminates three to five holes and must vanish at the two remaining large sizes. -/
theorem eighteen_cubic_forty_two_diagonals (holes failures diagonals flexes : Int)
    (hholes : holes ≤ 6 ∨ holes = 12) (hflexes : flexes ≤ 3)
    (hdiag : 0 ≤ diagonals ∧ flexes ≤ diagonals) (hcount : holes * (18 - holes) ≤ failures)
    (hmax : failures ≤ 72 - 3 * diagonals + 2 * flexes)
    (hthree : holes = 3 → 15 ≤ diagonals) (hfour : holes = 4 → 10 ≤ diagonals)
    (hfive : holes = 5 → 13 ≤ diagonals) :
    holes ≤ 2 ∨ ((holes = 6 ∨ holes = 12) ∧ diagonals = 0) := by
  by_cases hsmall : holes ≤ 2
  · exact Or.inl hsmall
  right
  have hcases : holes = 3 ∨ holes = 4 ∨ holes = 5 ∨ holes = 6 ∨ holes = 12 := by omega
  rcases hcases with h | h | h | h | h
  · have hd := hthree h
    subst holes
    omega
  · have hd := hfour h
    subst holes
    omega
  · have hd := hfive h
    subst holes
    omega
  · subst holes
    omega
  · subst holes
    omega

/-- A size-24 coset with a four-element doubling kernel has at most one retained image point when no diagonal completes. -/
theorem twenty_four_coset_sparse_image (imagePoints : Int)
    (hfibers : 18 ≤ 4 * (6 - imagePoints)) : imagePoints ≤ 1 := by
  omega

/-- Six tangents in the order-twenty model have four odd sources and two even sources. -/
theorem twenty_six_tangent_source_parities (oddSources evenSources : Int)
    (hsize : oddSources + evenSources = 6) (hparity : oddSources % 2 = 0)
    (hodd : oddSources ≤ 5) (heven : 6 + evenSources ≤ 9) :
    oddSources = 4 ∧ evenSources = 2 := by
  omega

/-- When both deleted labels are multiples of four, the source in that subgroup targets their sum. -/
theorem twenty_six_tangent_target (source otherSource deletedSum : Int)
    (hsubgroup : deletedSum % 4 = 0)
    (hretained : (-2 * otherSource - source + deletedSum) % 20 = 0)
    (hendpoints : (source + otherSource - 10 + deletedSum) % 20 = 0) :
    (source - 2 * deletedSum) % 20 = 0 ∧ (-2 * source - deletedSum) % 20 = 0 := by
  omega

/-- The two ways of summing the even endpoints contradict a nonzero source in the order-five subgroup. -/
theorem twenty_six_tangent_endpoint_sum (source firstHole secondHole : Int)
    (hsource : 0 < source ∧ source < 20) (hsubgroup : source % 4 = 0)
    (hendpoints : (source + firstHole + secondHole) % 20 = 0)
    (hmultiples : (firstHole + secondHole - source) % 20 = 0) : False := by
  omega

/-- The tangent levels 13 and 11 bring the ordered failure count down to 45. -/
theorem eighteen_low_tangent_failure_budget (triples tangents flexes diagonals failures : Int)
    (htriples : triples = 40 ∨ triples = 41) (hflexes : 0 ≤ flexes)
    (htangents : 93 - 2 * triples ≤ tangents) (hdiagonals : diagonals = tangents + flexes)
    (hcount : failures = 324 - 6 * triples - 3 * tangents - flexes) :
    failures ≤ 45 ∧ (failures = 45 → (diagonals = 11 ∨ diagonals = 13) ∧ ¬ (3 : Int) ∣ diagonals) := by
  omega

/-- Stabilizer divisibility leaves a gap from eight to twelve at this failure budget. -/
theorem eighteen_low_tangent_gap (loss stabilizer diagonals failures : Int)
    (hstab : 1 ≤ stabilizer ∧ stabilizer ≤ 6) (hsize : stabilizer ∣ 18)
    (hloss : stabilizer ∣ loss) (hdiagonals : stabilizer ∣ diagonals)
    (hfailures : stabilizer * stabilizer ∣ failures) (hmax : failures ≤ 45)
    (hexact : failures = 45 → ¬ (3 : Int) ∣ diagonals)
    (hbudget : loss * (18 - loss) + 2 * (loss - stabilizer) ≤ 2 * failures) :
    loss ≤ 7 ∨ 13 ≤ loss := by
  by_cases hlow : loss ≤ 7
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hstabCases : stabilizer = 1 ∨ stabilizer = 2 ∨ stabilizer = 3 ∨ stabilizer = 6 := by
    have hcases : stabilizer = 1 ∨ stabilizer = 2 ∨ stabilizer = 3 ∨ stabilizer = 4 ∨
        stabilizer = 5 ∨ stabilizer = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlossCases : loss = 8 ∨ loss = 9 ∨ loss = 10 ∨ loss = 11 ∨ loss = 12 := by omega
  rcases hlossCases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hstabCases with rfl | rfl | rfl | rfl <;> omega

/-- With at most 45 failures, an exterior point needs a full coset and three holes use the entire budget. -/
theorem eighteen_low_tangent_holes (inside outside holes failures : Int)
    (hsize : inside + outside = 18) (hholes : 0 ≤ holes) (hmax : failures ≤ 45)
    (hanchor : 2 * outside * (inside - outside) + holes * (inside - 9) ≤ failures)
    (hintersection : 2 * outside * (inside - outside) + holes * (inside - holes) ≤ failures) :
    (outside = 1 → holes = 0) ∧ (outside = 0 → holes ≤ 3 ∧ (holes = 3 → failures = 45)) := by
  constructor
  · intro hout
    subst outside
    have hi : inside = 17 := by omega
    subst inside
    have hcases : holes = 0 ∨ holes = 1 := by omega
    rcases hcases with rfl | rfl <;> omega
  · intro hout
    subst outside
    have hi : inside = 18 := by omega
    subst inside
    have hcap : holes ≤ 3 := by
      apply Classical.byContradiction
      intro hlarge
      have hprod := Int.mul_nonneg (show 0 ≤ holes - 4 by omega) (show 0 ≤ 14 - holes by omega)
      have hmin : holes * (18 - holes) = 56 + (holes - 4) * (14 - holes) := by grind
      omega
    refine ⟨hcap, ?_⟩
    intro hr
    subst holes
    omega

/-- These fifteen pairs recover the remaining order-19 labels from the three ordinary leaves. -/
theorem nineteen_cubic_label_propagation :
    ([(0, 9), (0, 17), (9, 17), (0, 12), (9, 2), (17, 10), (17, 7), (9, 7),
      (10, 12), (0, 14), (10, 3), (0, 6), (17, 3), (2, 13), (0, 4)] : List (Nat × Nat)).foldlM
        (fun labels (a, b) =>
          let third := (38 - a - b) % 19
          if a ∈ labels ∧ b ∈ labels ∧ third ∉ labels ∧ third ≠ 1 then
            some (third :: labels)
          else none)
        [0, 9, 17] = some [15, 4, 18, 13, 6, 5, 16, 3, 14, 11, 8, 7, 12, 2, 10, 0, 9, 17] := by
  decide

/-- The six-element quotient has losses at most two or at least six. -/
theorem six_cubic_quotient_gap (loss : Int) (hbudget : loss * (8 - loss) ≤ 12) :
    loss ≤ 2 ∨ 6 ≤ loss := by
  by_cases hlow : loss ≤ 2
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hprod := Int.mul_nonneg (show 0 ≤ loss - 3 by omega) (show 0 ≤ 5 - loss by omega)
  have hmin : loss * (8 - loss) = 15 + (loss - 3) * (5 - loss) := by grind
  omega

/-- The nine-element quotient has losses at most three or at least eight. -/
theorem nine_cubic_quotient_gap (loss : Int) (hbudget : loss * (11 - loss) ≤ 26) :
    loss ≤ 3 ∨ 8 ≤ loss := by
  by_cases hlow : loss ≤ 3
  · exact Or.inl hlow
  right
  apply Classical.byContradiction
  intro hhigh
  have hprod := Int.mul_nonneg (show 0 ≤ loss - 4 by omega) (show 0 ≤ 7 - loss by omega)
  have hmin : loss * (11 - loss) = 28 + (loss - 4) * (7 - loss) := by grind
  omega

/-- A stabilizer divisible by three forces the 40-triple branch and all three flexes. -/
theorem eighteen_cubic_stabilizer_multiple_three (triples flexes diagonals failures : Int)
    (htriples : triples = 40 ∨ triples = 41) (hflexes : flexes = 0 ∨ flexes = 3)
    (hdiag : 3 ∣ diagonals) (hdiv : 9 ∣ failures)
    (hcount : failures = 324 - 6 * triples - 3 * diagonals + 2 * flexes) :
    triples = 40 ∧ flexes = 3 := by
  omega

/-- Orders six, nine and eighteen leave only the six-element stabilizer with three tangents. -/
theorem eighteen_cubic_large_stabilizer (stabilizer tangents diagonals failures : Int)
    (hsize : stabilizer = 6 ∨ stabilizer = 9 ∨ stabilizer = 18)
    (htangents : 0 ≤ tangents ∧ tangents ≤ 12) (hdiag : diagonals = tangents + 3)
    (hfailures : failures = 81 - 3 * tangents)
    (hdivdiag : stabilizer ∣ diagonals) (hdivfailures : stabilizer * stabilizer ∣ failures) :
    stabilizer = 6 ∧ tangents = 3 ∧ diagonals = 6 ∧ failures = 72 := by
  rcases hsize with rfl | rfl | rfl <;> omega

/-- Four triples on six quotient points would give a nontrivial stabilizer; the remaining count is exact. -/
theorem six_cubic_quotient_count (triples diagonals flexes failures : Int)
    (htriples : triples ≤ 3) (hdiagonals : diagonals ≤ 5) (hflexes : 1 ≤ flexes)
    (hrelation : 3 * triples + diagonals - flexes = 13)
    (hfailures : failures = 10 - diagonals) :
    triples = 3 ∧ diagonals = 5 ∧ flexes = 1 ∧ failures = 5 := by
  omega

/-- With four saturated vertices in the nine-point case, no triple is entirely inside or outside them. -/
theorem nine_cubic_saturated_counts (none one two three : Int) (hnone : 0 ≤ none) (hthree : 0 ≤ three)
    (htotal : none + one + two + three = 10)
    (hpairs : two + 3 * three = 6) (hincidences : one + 2 * two + 3 * three = 16) :
    none = 0 ∧ one = 4 ∧ two = 6 ∧ three = 0 := by
  omega

/-- Once ten quotient triples are excluded, the order-two branch can only have 40 triples and eight to ten tangents. -/
theorem eighteen_cubic_order_two_quotient (triples tangents flexes quotientTriples quotientDiagonals : Int)
    (htriples : triples = 40 ∨ triples = 41) (hflexes : 0 ≤ flexes ∧ flexes ≤ 3)
    (htangents : 0 ≤ tangents) (hforty : triples = 40 → tangents ≤ 10)
    (hfortyone : triples = 41 → tangents ≤ 8) (hquotient : quotientTriples ≠ 10)
    (hcount : triples = 4 * quotientTriples + quotientDiagonals - flexes)
    (hdiag : 2 * quotientDiagonals = tangents + flexes) :
    triples = 40 ∧ quotientTriples = 9 ∧ 8 ≤ tangents ∧ tangents ≤ 10 := by
  omega

/-- An order-two stabilizer at the 52-failure boundary would give four quotient tangents. -/
theorem eighteen_order_two_fifty_two (tangents flexes failures quotientFailures quotientDiagonals : Int)
    (htangents : tangents ≤ 10) (hflexes : flexes ≤ 3) (hmax : failures ≤ 52)
    (hcount : failures = 84 - 3 * tangents - flexes)
    (hquotient : failures = 4 * quotientFailures) (hdiagonals : 2 * quotientDiagonals = tangents + flexes) :
    quotientFailures = 13 ∧ quotientDiagonals - flexes = 4 := by
  omega

/-- A loss of four or seven at thirteen failures leaves two minimal omitted lists. -/
theorem nine_thirteen_omissions (loss failures first second : Int)
    (hloss : loss = 4 ∨ loss = 7) (hmax : failures ≤ 13)
    (hfirst : loss - 1 ≤ first) (hsecond : loss - 1 ≤ second)
    (hbudget : loss * (9 - loss) + first + second ≤ 2 * failures) :
    failures = 13 ∧ first = loss - 1 ∧ second = loss - 1 := by
  rcases hloss with rfl | rfl <;> omega

/-- A middle loss under the boundary budget needs at least seven unit discrepancies. -/
theorem eighteen_tangent_boundary_omissions (loss failures omitted zeroes units : Int)
    (hloss : 9 ≤ loss ∧ loss ≤ 13) (hmax : failures ≤ 52) (hzeroes : zeroes ≤ 1)
    (hcases : zeroes = 0 ∨ units ≤ 2) (hweights : 2 * (loss - zeroes) - units ≤ omitted)
    (hbudget : loss * (18 - loss) + 2 * omitted ≤ 2 * failures) : 7 ≤ units := by
  have hvalues : loss = 9 ∨ loss = 10 ∨ loss = 11 ∨ loss = 12 ∨ loss = 13 := by omega
  rcases hvalues with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Kneser's period bound places a difference set below size thirteen in the four-element period case. -/
theorem eighteen_unit_difference_period (period cosets differences : Int)
    (hperiod : 1 ≤ period) (hcosets : 2 ≤ cosets) (hfill : 7 ≤ period * cosets)
    (hkneser : (2 * cosets - 1) * period ≤ differences) (hsize : differences ≤ 20) :
    13 ≤ differences ∨ (period = 4 ∧ cosets = 2) := by
  have hproduct := Int.mul_le_mul_of_nonneg_right (show 3 ≤ 2 * cosets - 1 by omega)
    (show 0 ≤ period by omega)
  have hcases : period = 1 ∨ period = 2 ∨ period = 3 ∨ period = 4 ∨ period = 5 ∨ period = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Iterating Kneser on the quotient forces the difference set into one period class of its fourfold sum. -/
theorem eighteen_unit_fourfold_period (period cosets differences fourfold : Int)
    (hperiod : 1 ≤ period) (hcosets : 1 ≤ cosets) (hsize : 13 ≤ differences)
    (hfill : differences ≤ cosets * period)
    (hkneser : (4 * cosets - 3) * period ≤ fourfold) (hfourfold : fourfold ≤ 32) : cosets = 1 := by
  by_cases hone : cosets = 1
  · exact hone
  have hprod := Int.mul_le_mul_of_nonneg_right (show 5 * cosets ≤ 2 * (4 * cosets - 3) by omega)
    (show 0 ≤ period by omega)
  have hlhs : (5 * cosets) * period = 5 * (cosets * period) := by grind
  have hrhs : (2 * (4 * cosets - 3)) * period = 2 * ((4 * cosets - 3) * period) := by grind
  omega

/-- Partial cosets of order four are constrained by the mean loss and the residue of eighteen. -/
theorem eighteen_order_four_occupancies (ones twos threes full : Int)
    (hcounts : 0 ≤ ones ∧ 0 ≤ twos ∧ 0 ≤ threes)
    (hloss : 3 * ones + 4 * twos + 3 * threes ≤ 8)
    (hfill : ones + 2 * twos + 3 * threes + 4 * full = 18) :
    (ones = 0 ∧ twos = 1 ∧ threes = 0) ∨ (ones = 2 ∧ twos = 0 ∧ threes = 0) ∨
      (ones = 0 ∧ twos = 0 ∧ threes = 2) := by
  have hpartial : ones + twos + threes ≤ 2 := by omega
  have hones : ones = 0 ∨ ones = 1 ∨ ones = 2 := by omega
  have htwos : twos = 0 ∨ twos = 1 ∨ twos = 2 := by omega
  have hthrees : threes = 0 ∨ threes = 1 ∨ threes = 2 := by omega
  rcases hones with rfl | rfl | rfl <;> rcases htwos with rfl | rfl | rfl <;>
    rcases hthrees with rfl | rfl | rfl <;> omega

/-- A loss-eight subgroup of order at least 26 must put at least fifteen old points in the anchor coset. -/
theorem eighteen_large_low_loss_coset (inside : Int) (hinside : 7 ≤ inside)
    (haverage : 260 ≤ inside * inside + (18 - inside) * (18 - inside)) : 15 ≤ inside := by
  apply Classical.byContradiction
  intro hsmall
  have hprod := Int.mul_nonneg (show 0 ≤ 14 - inside by omega) (show 0 ≤ inside - 4 by omega)
  have hcap : inside * inside + (18 - inside) * (18 - inside) + 2 * ((14 - inside) * (inside - 4))
      = 212 := by grind
  omega

/-- A seven-point unit-discrepancy coset allows at most one outlier outside its reflection pair. -/
theorem eighteen_seven_point_coset (outside : Int)
    (hsize : outside ≤ 5) (hbudget : outside * (7 - outside) ≤ 7) : outside ≤ 1 := by
  apply Classical.byContradiction
  intro hlarge
  have hprod := Int.mul_nonneg (show 0 ≤ outside - 2 by omega) (show 0 ≤ 5 - outside by omega)
  have hmin : outside * (7 - outside) = 10 + (outside - 2) * (5 - outside) := by grind
  omega

/-- When the second large coset does not complete into the union, the three disjoint failure counts exceed 51. -/
theorem eighteen_two_coset_nonclosure (inside second outliers target failures : Int)
    (hinside : inside = 8 ∨ inside = 9) (hsecond : inside - 1 ≤ second)
    (hsize : inside + second + outliers = 18) (htarget : 0 ≤ target ∧ target ≤ outliers)
    (hfailures : second * (second - target) + 2 * target * (inside - outliers) +
      inside * max 0 (inside - second) ≤ failures) : 57 ≤ failures := by
  have hout : outliers = 18 - inside - second := by omega
  subst outliers
  rcases hinside with rfl | rfl
  · have hcases : second = 7 ∨ second = 8 ∨ second = 9 ∨ second = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  · have hcases : second = 8 ∨ second = 9 := by omega
    rcases hcases with rfl | rfl <;> omega

/-- The anchor and intersection counts at the boundary permit at most three holes. -/
theorem eighteen_tangent_boundary_holes (holes failures : Int)
    (hmax : failures ≤ 52) (hanchor : 8 * holes ≤ failures)
    (hintersection : holes * (18 - holes) ≤ failures) : holes ≤ 3 := by
  apply Classical.byContradiction
  intro hlarge
  have hprod := Int.mul_nonneg (show 0 ≤ holes - 4 by omega) (show 0 ≤ 14 - holes by omega)
  have hmin : holes * (18 - holes) = 56 + (holes - 4) * (14 - holes) := by grind
  omega

/-- With ten and eight points in the two cosets, sizes above ten give too many failed completions. -/
theorem eighteen_tangent_boundary_two_cosets (coset failures : Int)
    (hsize : 10 ≤ coset) (haverage : 10 * coset ≤ 164) (hfailures : failures ≤ 52)
    (hmissing : (coset - 10) * (36 - 2 * coset) + 2 * (coset - 8) * (18 - coset) ≤ failures) :
    coset = 10 := by
  apply Classical.byContradiction
  intro hne
  have hprod := Int.mul_nonneg (show 0 ≤ coset - 11 by omega) (show 0 ≤ 16 - coset by omega)
  have hmin : (coset - 10) * (36 - 2 * coset) + 2 * (coset - 8) * (18 - coset) =
      56 + 4 * ((coset - 11) * (16 - coset)) := by grind
  omega

/-- The balanced two-coset occupancies and small translation loss leave only sizes nine or ten. -/
theorem eighteen_small_two_cosets (coset failures : Int)
    (hsize : 9 ≤ coset) (haverage : 14 * coset ≤ 170) (hfailures : failures ≤ 52)
    (hmissing : 2 * (coset - 9) * (2 * (18 - coset)) ≤ failures) : coset = 9 ∨ coset = 10 := by
  have hcases : coset = 9 ∨ coset = 10 ∨ coset = 11 ∨ coset = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

/-- Three holes at the boundary force the 40-triple branch and exactly 45 failures. -/
theorem eighteen_tangent_boundary_three_holes (triples tangents flexes diagonals failures : Int)
    (htriples : triples = 40 ∨ triples = 41) (htangents : tangents ≤ 92 - 2 * triples)
    (hflexes : flexes ≤ 3) (hdiagonals : diagonals = tangents + flexes) (hb : 15 ≤ diagonals)
    (hfailures : failures = 324 - 6 * triples - 3 * tangents - flexes) :
    triples = 40 ∧ tangents = 12 ∧ flexes = 3 ∧ failures = 45 := by
  omega

/-- Zero sums of the full and retained tangent sources force a zero sum of the holes modulo 21. -/
theorem twenty_one_deleted_source_sum (holes inverseSources retained : Int)
    (hremoved : (holes + inverseSources + retained) % 21 = 0)
    (hinverse : (2 * inverseSources + holes) % 21 = 0) (hretained : retained % 21 = 0) :
    holes % 21 = 0 := by
  omega

/-- At least 53 failures allow at most one flex when the ordinary tangent bound is attained. -/
theorem eighteen_tangent_boundary_flexes (triples tangents flexes failures : Int)
    (hflexes : 0 ≤ flexes) (hcount : 53 ≤ failures)
    (hfailures : failures = 324 - 6 * triples - 3 * tangents - flexes) :
    tangents ≤ 90 - 2 * triples ∧ (tangents = 90 - 2 * triples → flexes ≤ 1) := by
  omega

end OrchardThreshold
