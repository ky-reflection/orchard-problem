"""Build all public roots and audit the main statements in a fresh Lean process."""
import re
import subprocess
import sys

from audit_formalization import ALLOWED, PUBLIC, ROOT, TRIPLES, check, code

ENTRY = "research.translation.MultiplicityCollision"
EXTRA = "research.translation.CriticalScale"
ARC = "research.translation.ArcResults"
NS = "Orchard.RealRows.TheoremC."
NAMES = [
    "OrchardAudit86.stability",
    "OrchardAudit86.subquadratic",
    "OrchardAudit86.canonical",
    "OrchardAudit86.raw_subquadratic",
    "OrchardAudit86.projective_stability",
    "OrchardAudit86.projective_subquadratic",
    "Orchard.upper_from_875",
    "Orchard.maximum_from_875",
    "Orchard.least_le_875",
    "Orchard.Nineteen.threshold_lower",
    "Orchard.RealRows.Rigidity.classification",
    "Orchard.RealRows.Rigidity.complete_coset",
    "Orchard.RealRows.Second.complete_spectrum",
    "Orchard.RealRows.Second.second_upper",
    "Orchard.RealRows.Second.noncomplete_maximum",
    "Orchard.RealRows.Second.above_second",
    "Orchard.RealRows.Second.defect_spectrum",
    "Orchard.RealRows.Second.unique_hole",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.fresh_preserving",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.extend_preserving",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.pure_simple",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.padded_simple",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.all_scales_simple",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.at_most_three",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.no_large",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.ordinary_count",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.same_profile",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.profile_pairs",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.profile_failure",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.profile_threshold",
    "Orchard.RealRows.TheoremC.Spectrum.Collision.example_342",
    "Orchard.ZeroCount.Edge.tenth",
    "Orchard.ZeroCount.invariant",
    "Orchard.ZeroCount.descend",
    "Orchard.ZeroCount.vieta",
    "Orchard.ZeroCount.Family.encoded",
    "Orchard.ZeroCount.Family.elem",
    "Orchard.ZeroCount.Family.orbit_coeff",
    "Orchard.ZeroCount.Family.characteristic",
    "Orchard.ZeroCount.split_zero",
    "Orchard.ZeroCount.least_cut",
    "Orchard.ZeroCount.Family.split_value",
    "Orchard.ZeroCount.Family.roots_simple",
    "Orchard.ZeroCount.Family.Rat.P",
    "Orchard.ZeroCount.Family.Rat.zero",
    "Orchard.ZeroCount.Family.Rat.pow",
    "Orchard.ZeroCount.Family.root_diff",
    "Orchard.ZeroCount.Family.Rat.diff",
    "Orchard.ZeroCount.Family.cont_read",
    "Orchard.ZeroCount.Family.Rat.fraction",
    "Orchard.ZeroCount.Family.Rat.split",
    "Orchard.ZeroCount.clear_between",
    "Orchard.ZeroCount.open_gap",
    "Orchard.ZeroCount.Clear.mono",
    "Orchard.ZeroCount.Clear.bin_eq",
    "Orchard.ZeroCount.partition_bound",
    "Orchard.ZeroCount.refine_cuts",
    "Orchard.ZeroCount.quotient_rigid",
    "Orchard.ZeroCount.Family.weighted",
    "Orchard.ZeroCount.Family.good_rat",
    "Orchard.ZeroCount.Family.Good.zero",
    "Orchard.ZeroCount.Family.Good.one",
    "Orchard.ZeroCount.Family.Good.up",
    "Orchard.ZeroCount.Family.Good.raise",
    "Orchard.ZeroCount.Family.Good.plus",
    "Orchard.ZeroCount.Family.Good.times",
    "Orchard.ZeroCount.Family.Good.minus",
    "Orchard.ZeroCount.Family.Good.mono",
    "Orchard.ZeroCount.Family.Good.grow",
    "Orchard.ZeroCount.Family.Good.product",
    "Orchard.ZeroCount.Family.Good.descend",
    "Orchard.ZeroCount.Family.Good.adjoin",
    "Orchard.ZeroCount.coef_build",
    "Orchard.ZeroCount.fit_build",
    "Orchard.ZeroCount.reconstruct",
    "Orchard.ZeroCount.sample_eq",
    "Orchard.ZeroCount.rescale",
    "Orchard.ZeroCount.Family.Good.pow",
    "Orchard.ZeroCount.Family.Good.self",
    "Orchard.ZeroCount.Family.Good.samples",
    "Orchard.ZeroCount.sign",
    "Orchard.ZeroCount.monotone",
    "Orchard.ZeroCount.middle_step",
    "Orchard.ZeroCount.budget",
    "Orchard.ZeroCount.short_scale",
    "Orchard.ZeroCount.side_dist",
    "Orchard.ZeroCount.levels",
    "Orchard.ZeroCount.bin_floor",
    "Orchard.ZeroCount.factor_pos",
    "Orchard.ZeroCount.layer_exists",
    "Orchard.ZeroCount.boxes_bound",
    "Orchard.ZeroCount.scale_cover",
    "Orchard.ZeroCount.Patch.rat_velocity",
    "Orchard.ZeroCount.Patch.x_good",
    "Orchard.ZeroCount.Patch.xy_good",
    "Orchard.ZeroCount.Patch.u_mem",
    "Orchard.ZeroCount.Patch.v_mem",
    "Orchard.ZeroCount.Patch.split_all",
    "Orchard.ZeroCount.Patch.marked_bound",
    "Orchard.ZeroCount.Patch.good",
    "Orchard.ZeroCount.Patch.init_mem",
    "Orchard.ZeroCount.Patch.step",
    "Orchard.ZeroCount.Patch.jet_der",
    "Orchard.ZeroCount.Patch.jet_cuts",
    "Orchard.ZeroCount.Patch.local_motion",
    "Orchard.ZeroCount.Patch.graph_der",
    "Orchard.ZeroCount.Patch.graph_bound",
    "Orchard.ZeroCount.Patch.spacing",
    "Orchard.ZeroCount.Patch.short_patch",
    "Orchard.ZeroCount.Patch.count",
    "Orchard.ZeroCount.normalize",
    "Orchard.ZeroCount.rate_pos",
    "Orchard.ZeroCount.signed_grid",
    "Orchard.ZeroCount.mesh_box",
    "Orchard.ZeroCount.physical_bound",
    "Orchard.ZeroCount.pencil_budget",
    "Orchard.ZeroCount.grid_budget",
    "Orchard.ZeroCount.choose_scale",
    "Orchard.ZeroCount.grid_power",
    "Orchard.PencilProfile.poly_free",
    "Orchard.PencilProfile.rat_free",
    "Orchard.PencilProfile.irreducible_cubic",
    "Orchard.ProjectiveCubic.PencilAxes.few",
    "Orchard.ProjectiveCubic.PencilAxes.generic_den",
    "Orchard.ProjectiveCubic.PencilAxes.generic_param",
    "Orchard.ProjectiveCubic.PencilAxes.unit_poly",
    "Orchard.ProjectiveCubic.PencilAxes.rat_poly",
    "Orchard.ProjectiveCubic.PencilAxes.germ_zero",
    "Orchard.ProjectiveCubic.PencilAxes.realize_injective",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.congr",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.add",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.sub",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.mul",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.neg",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.div",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.poly",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.const",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.arg",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.ord",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.pow",
    "Orchard.ProjectiveCubic.PencilAxes.Reg.eval",
    "Orchard.ProjectiveCubic.PencilAxes.closed_pull",
    "Orchard.ProjectiveCubic.PencilAxes.VecReg.sec",
    "Orchard.ProjectiveCubic.PencilAxes.VecReg.param",
    "Orchard.ProjectiveCubic.PencilAxes.VecReg.slot",
    "Orchard.ProjectiveCubic.PencilAxes.generic_reg",
    "Orchard.ProjectiveCubic.PencilAxes.scaled_coords",
    "Orchard.ProjectiveCubic.PencilAxes.reflect_closed",
    "Orchard.ProjectiveCubic.PencilAxes.reflect_twice",
    "Orchard.ProjectiveCubic.PencilAxes.reflect_spec",
    "Orchard.ProjectiveCubic.PencilAxes.move_spec",
    "Orchard.ProjectiveCubic.PencilAxes.move_zero",
    "Orchard.ProjectiveCubic.PencilAxes.move_add",
    "Orchard.ProjectiveCubic.PencilAxes.scalar_spec",
    "Orchard.ProjectiveCubic.PencilAxes.move_scalar",
    "Orchard.ProjectiveCubic.PencilAxes.periodic_move",
    "Orchard.ProjectiveCubic.PencilAxes.unit_generic",
    "Orchard.ProjectiveCubic.PencilAxes.trail_generic",
    "Orchard.ProjectiveCubic.PencilAxes.trail_translate",
    "Orchard.ProjectiveCubic.PencilAxes.coeff_shift",
    "Orchard.ProjectiveCubic.PencilAxes.read_scalar",
    "Orchard.ProjectiveCubic.PencilAxes.read_coeff",
    "Orchard.ProjectiveCubic.PencilAxes.read_X",
    "Orchard.ProjectiveCubic.PencilAxes.shifted_eval",
    "Orchard.ProjectiveCubic.PencilAxes.algebraic_marks",
    "Orchard.ProjectiveCubic.PencilAxes.slope_trans",
    "Orchard.ProjectiveCubic.PencilAxes.slope_realize",
    "Orchard.ProjectiveCubic.PencilAxes.substitute_inj",
    "Orchard.ProjectiveCubic.PencilAxes.substitution",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.idx_inj",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.fit_zero",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.depend",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.vec_fit",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.eliminate",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.enc_eval",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.enc_coeff",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.enc_degree",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.test_eq",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.consequence",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.drop",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.some_partial",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.chain",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.bounds",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.derivative_fit",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.symmetric_ratio",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.regular",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.test_cont",
    "Orchard.RealRows.TheoremC.Spectrum.Elim.tests",
    "Orchard.ProjectiveCubic.PencilAxes.compile_ne",
    "Orchard.ProjectiveCubic.PencilAxes.compile_read",
    "Orchard.ProjectiveCubic.PencilAxes.compiled_marks",
    "Orchard.RealRows.TheoremC.Spectrum.primitive_descent",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.squarefree",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.node",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.rate_quotient",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.cleared",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.smooth_obstruction",
    "Orchard.RealRows.TheoremC.Spectrum.Primitive.node_obstruction",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.rolle_step",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.nodal",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.diff_mvt",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.delta_mul",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.delta_det",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.gap_ne",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.det_bound",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.determinant_estimate",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.twenty",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.fortyfive",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.grid_det",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.grid_lower",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.ten_upper",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.short_vanish",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.strict_exponent",
    "Orchard.ProjectiveCubic.PencilAxes.increasing_bound",
    "Orchard.ProjectiveCubic.PencilAxes.oriented_bound",
    "Orchard.ProjectiveCubic.PencilAxes.Joined.coordinates_exist",
    "Orchard.ProjectiveCubic.PencilAxes.Joined.law",
    "Orchard.ProjectiveCubic.PencilAxes.Joined.rigidity",
    "Orchard.ProjectiveCubic.PencilAxes.projection_rigidity",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.ex_inj",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.cubic_nonzero",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.cubic_degree",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.common_cubic",
    "Orchard.RealRows.TheoremC.Spectrum.Mesh.short_cubic",
    "Orchard.ProjectiveCubic.PencilAxes.Branch.integer",
    "Orchard.ProjectiveCubic.PencilAxes.Branch.grid",
    "Orchard.ProjectiveCubic.PencilAxes.Joined.grid",
    "Orchard.Additive.obstruction",
    "Orchard.RealRows.Sync.split_axes",
    "Orchard.RealRows.Sync.View.row_bases",
    "Orchard.RealRows.Sync.synchronize",
    "Orchard.Grid.extract",
    "Orchard.ProjectiveCubic.star_eq_iff",
    "Orchard.ProjectiveCubic.medial",
    "Orchard.ProjectiveCubic.completion",
    "Orchard.CompletionClosed.recenter",
    "Orchard.CompletionClosed.complementary", "Orchard.card_missingPairs_identity",
    "Orchard.GroupModel.count", "Orchard.triples_insert", "Orchard.card_partners",
    "Orchard.RealRows.Quantization.Model.unique",
] + [NS + name for name in (
    "statement_iff_direct", "defect_exact", "parent_iff", "ceiling",
    "size", "input", "recover", "short_cost", "Interior.reduce", "clean_loss",
    "coordinate", "trimmed", "big_grid", "vertical_vectors", "vector_gap",
    "Support.nine", "blocks_count", "incidence_of_blocks", "Schedule.blocks",
    "Sweep.schedule", "Ranking.sweep", "Orders.ranking", "Branches.orders",
    "conditional_C", "conditional_via_branches",
    "Fibre.stable", "Fibre.compare_interval", "Graph.exceptions", "common",
    "comparison", "change_bound", "samples", "branch_goal", "incidence", "conditional_three",
    "Chords.chart", "Chords.neighbour", "Chords.factor_line", "Chords.windows",
    "Chords.live_bound", "Chords.Setting.mass", "Chords.intersections", "Chords.upper",
    "Chords.internal", "Chords.outside", "Chords.exclude", "conic_goal", "conditional_two",
    "Graph.cells", "Shape.shift_nine", "Graph.lattice", "Support.lattice",
    "Direction.adjacent", "Direction.interval", "Rechart.cyclic", "Rechart.sign_iff",
    "Rechart.image_inj", "Rechart.pullback", "Rechart.support", "FrameGrid.pieces",
    "FrameGrid.strip_order", "FrameGrid.mixed_unique", "FrameGrid.crowded_strip",
    "FrameGrid.partition",
    "FrameGrid.near_count", "FrameGrid.bin_area", "FrameGrid.line_cap",
    "FrameGrid.support_cap", "FrameGrid.strip_bound", "FrameGrid.total_bound",
    "FrameGrid.parameters", "FrameGrid.scales", "FrameGrid.cheapest",
    "FrameGrid.insufficient", "grid_goal", "conditional_one",
    "Rechart.Upright.projection", "Rechart.Upright.increment",
    "Rechart.Upright.consecutive", "Rechart.Upright.canonical", "Rechart.shift",
    "Segments.lattice", "Segments.overlap",
    "Rechart.extend", "Rechart.vertical", "Rechart.transport", "Crossing.common",
    "Crossing.forbidden", "crossing_limit",
    "APcover.unique_site", "APcover.assign", "APcover.overlap",
    "Pencil.meet", "Pencil.single", "Pencil.on_iff", "Pencil.through",
    "Pencil.step_rel", "Pencil.rel_diag", "Pencil.Window.unique", "Pencil.arc_of_base",
    "Pencil.fork", "Pencil.arc_bound", "Pencil.tickets", "Pencil.four", "Pencil.reach_bound",
    "Pencil.Walk.marks", "Pencil.Walk.reaches", "Pencil.chart", "Pencil.Pole.col",
    "Pencil.upright", "Pencil.live", "Pencil.Live.vertical", "Pencil.neighbours",
    "Pencil.pack", "Pencil.ap", "Pencil.join_bound", "Pencil.cut_bound", "Pencil.excluded_bound",
    "Pencil.keep_loss", "Pencil.concentrate", "Pencil.all_joints", "Pencil.heavy_bound",
    "Pencil.rare_bound", "Pencil.charge_bound", "Pencil.disjoint_core",
    "Pencil.resolve", "Pencil.finish", "Pencil.window", "Pencil.long_enough",
    "Pencil.d_bound", "Pencil.limits", "Pencil.expenses", "pencil_goal", "theorem_C",
    "direct_C", "real_exponent", "real_ceiling", "translate", "statement_iff_real", "real_C",
    "edits_eq", "retained_image", "outside_count", "retained_smooth", "retained_labels",
    "intersection_count", "hole_count", "weight_identity", "model_weight", "model_nonempty_iff",
    "model_iff", "parent_model",
    "unique_in_ball", "canonical_size", "pair_balance", "subset_defect", "retained_defect",
    "insertion_cost", "extension_cost", "weighted_edit_bound", "edit_bound",
    "canonical", "statement_iff_plus", "theorem_C_plus", "NearParent.separation",
    "NearParent.nearest", "NearParent.distance", "NearParent.is_unique_nearest",
    "parent_iff_real", "real_parent_normal", "exact_lines", "raw_defect", "real_edit_bound",
    "statement_plus_iff_real", "real_C_plus", "NearParent.ratio", "canonical_distance",
    "tangent_same", "completion_same", "majority_completion", "majority_subset",
    "joint_recovery", "third_radius", "half_separation", "NearParent.half",
    "sharp_canonical", "Nested.shifted", "Nested.nested", "Nested.sharp_examples",
    "Spectrum.read_model", "Spectrum.decode_near", "Spectrum.balance", "Spectrum.lost_le",
    "Spectrum.pure_identity", "Spectrum.edit_identity", "Spectrum.retained_identity",
    "Spectrum.loss_side", "Spectrum.gain_side", "Spectrum.discrepancy", "Spectrum.rounding",
    "Spectrum.finite_readout", "Spectrum.gained_bound", "Spectrum.gained_real",
    "Spectrum.destruction_bound", "Spectrum.model_eq", "Spectrum.normalized_range",
    "Spectrum.relative_bound", "Spectrum.model_control", "Spectrum.remainder_bound",
    "Spectrum.relative_limit", "Spectrum.loss_limit", "Spectrum.quantization_iff",
    "Spectrum.readout", "Spectrum.loss_ratio_le", "Spectrum.quantization_of_cap",
    "Spectrum.pure_window", "Spectrum.choose_holes", "Spectrum.deletion_family",
    "Spectrum.ray_iff", "Spectrum.lift_one", "Spectrum.affine_rays",
    "Spectrum.site_pair", "Spectrum.site_cap", "Spectrum.rays_marks",
    "Spectrum.ext_card", "Spectrum.ext_not", "Spectrum.deletion",
    "Spectrum.loss_union", "Spectrum.overlap", "Spectrum.incidence_loss",
    "Spectrum.pencil_count", "Spectrum.incidence_grid", "Spectrum.incidence_cube",
    "Spectrum.parent_count", "Spectrum.counts", "Spectrum.incidence_bound",
    "Spectrum.ratio_bound", "Spectrum.incidence_limit", "Spectrum.incidence_iff",
    "Spectrum.clip", "Spectrum.visible_iff", "Spectrum.infinity_count",
    "Spectrum.sample", "Spectrum.distanceZ_min", "Spectrum.Weighted.scalar",
    "Spectrum.large_half", "Spectrum.compare_div", "Spectrum.sqrt_half",
    "Spectrum.canonical_sparse", "Spectrum.SparseSum.weighted", "Spectrum.Sparse.samples",
    "Spectrum.sample_small", "Spectrum.Scalar.local_readout", "Spectrum.Scalar.sparse",
    "Spectrum.scalar_iff_weighted", "Spectrum.weighted_iff_sparse", "Spectrum.squeeze_power",
    "Spectrum.cube_outside", "Spectrum.subcritical_of_cube", "Spectrum.outside_cube_bound",
    "Spectrum.cube_quantization", "Spectrum.UniformTail.sparse", "Spectrum.high_size",
    "Spectrum.SparseSum.tail", "Spectrum.sparse_iff_tail", "Spectrum.Shift.no_period",
    "Spectrum.Shift.ideal_bound", "Spectrum.Shift.no_shift", "Spectrum.Shift.packing", "Spectrum.Shift.translated_factors",
    "Spectrum.grid_barrier", "Spectrum.many_grid_barrier", "Spectrum.PowerBound.sparse",
    "Spectrum.quantization_criteria",
    "Spectrum.ray_power",
    "Spectrum.ray_saving",
    "Spectrum.incidence_saving",
    "Spectrum.linear_power_bound",
    "Spectrum.critical_incidence",
    "Spectrum.canonical_cap",
    "Spectrum.subcritical",
    "Spectrum.Band.two_marks",
    "Spectrum.Band.correction_le",
    "Spectrum.Band.arithmetic",
    "Spectrum.Band.window",
    "Spectrum.Band.uniform",
    "Spectrum.Band.fibre",
    "Spectrum.Band.layers",
    "Spectrum.Band.canonical",
    "Spectrum.Band.outer",
    "Spectrum.Band.place",
    "Spectrum.Band.inner",
    "Spectrum.Band.expand",
    "Spectrum.Band.approx",
    "Spectrum.Band.crossing",
    "Spectrum.Band.regime",
    "Spectrum.Band.Regime.large",
    "Spectrum.Band.Regime.small_marks",
    "Spectrum.Band.Regime.sizes",
    "Spectrum.Band.Regime.products",
    "Spectrum.Band.Regime.noise",
    "Spectrum.Band.Regime.upper",
    "Spectrum.Band.Regime.sample",
    "Spectrum.Band.slopes",
    "Spectrum.Band.Regime.pointwise",
    "Spectrum.Band.Regime.cover",
    "Spectrum.Band.Regime.both",
    "Spectrum.Band.limit_of_covers",
    "Spectrum.Band.finite",
    "Spectrum.Band.Regime.same",
    "Spectrum.Band.critical_band",
    "Spectrum.Band.model_band",
    "Spectrum.Band.track",
    "Spectrum.Band.bounded_range",
    "Spectrum.Band.error_bound",
    "Spectrum.Band.controlled",
    "Spectrum.Band.weight_limit",
    "Spectrum.Band.error_eq",
    "Spectrum.Band.bounds_of_weight",
    "Spectrum.Band.bounds",
    "Spectrum.Band.limit_mem",
    "Spectrum.Band.attained",
    "Spectrum.Band.floor_scale",
    "Spectrum.Band.offset_spectrum",
    "Spectrum.Band.adjacent_scale",
    "Spectrum.Band.adjacent_iff",
    "Spectrum.Band.decoder",
    "Spectrum.Band.read_inside",
    "Spectrum.Band.bad_point",
    "Spectrum.Band.right_constraint",
    "Spectrum.Band.reads_iff",
    "Spectrum.Band.ordinary_readout",
    "Spectrum.Band.centered_readout",
    "Spectrum.Band.continuous_readout",
    "Spectrum.Collision.unit",
    "Spectrum.Collision.no_flex",
    "Spectrum.Collision.arrow",
    "Spectrum.Collision.subgroup",
    "Spectrum.Collision.positive",
    "Spectrum.Collision.positive_sizes",
    "Spectrum.Collision.pattern",
    "Spectrum.Collision.rows",
    "Spectrum.Collision.successes",
    "Spectrum.Collision.tangent_odd",
    "Spectrum.Collision.punctured_counts",
    "Spectrum.Collision.transport",
    "Spectrum.Collision.realize",
    "Spectrum.Collision.first",
    "Spectrum.Collision.second",
    "Spectrum.Collision.exact_pair",
    "Spectrum.Collision.grow",
    "Spectrum.Collision.ratio",
    "Spectrum.Collision.half",
    "Spectrum.Collision.collisions",
    "Spectrum.Collision.arbitrarily_large",
    "Spectrum.Collision.select_failure",
    "Spectrum.Collision.always_wrong",
    "Spectrum.Collision.no_decoder",
    "Spectrum.Collision.fresh",
    "Spectrum.Collision.extend",
    "Spectrum.Collision.padded",
    "Spectrum.Collision.weight_to_observation",
    "Spectrum.Collision.extra_scale",
    "Spectrum.Collision.all_scales",
    "Spectrum.Collision.fail_above",
    "Spectrum.Collision.below",
    "Spectrum.Collision.decoder_threshold",
    "Spectrum.weighted",
    "Spectrum.scalar",
    "Spectrum.sparse_sum",
    "Spectrum.uniform_tail",
    "Spectrum.error_fraction", "Spectrum.spaced", "Spectrum.critical",
)]


# Keep the consumer statement outside the imported Lean definitions. This
# also catches a future change in the exponent, error, or coset quantifiers.
CONSUMER = r"""
open Orchard Orchard.ProjectiveCubic
open scoped Classical
example : (1.5001 : ℝ) = 3/2 + 1/10000 := by norm_num
example :
    ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (Orchard.linesOfSize S 3).card
      (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
      ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
        (∃ o : Pt C, letI := asGroup o (medial C)
          ∃ (H : AddSubgroup (Pt C)) (_ : Fintype H) (a : Pt C),
            B = Finset.univ.image (fun h : H => (h : Pt C) + a)) ∧
        (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧
        (S.image Homogeneous.lift \ B.image Pt.rep).card +
          (B.image Pt.rep \ S.image Homogeneous.lift).card ≤
          1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ := @real_C

-- These consumer definitions use no TheoremC predicates or distances.
noncomputable section
def AuditParent (K : Finset Homogeneous) : Prop :=
  ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
    (∃ o : Pt C, letI := asGroup o (medial C)
      ∃ (H : AddSubgroup (Pt C)) (_ : Fintype H) (a : Pt C),
        B = Finset.univ.image (fun h : H => (h : Pt C) + a)) ∧
    (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧ K = B.image Pt.rep

def auditEdits (S : Finset (ℝ × ℝ)) (H : Finset Homogeneous) :=
  (S.image Homogeneous.lift \ H).card + (H \ S.image Homogeneous.lift).card

example : ∀ (S : Finset (ℝ × ℝ)) (l : Set (ℝ × ℝ)),
    l ∈ linesOfSize S 3 ↔ IsLine l ∧ (S.filter (· ∈ l)).card = 3 := @exact_lines

example : ∀ S : Finset (ℝ × ℝ),
    let t := (linesOfSize S 3).card
    3*t ≤ S.card.choose 2 ∧ S.card.choose 2 - 3*t = defects S ∧
      (S.offDiag.filter fun xy => (S.filter fun z => Collinear xy.1 xy.2 z).card ≠ 3).card =
        2*(S.card.choose 2 - 3*t) := @raw_defect

-- The reverse estimate has no threshold and no range or radius hypothesis.
example : ∀ {H : Finset Homogeneous} (S : Finset (ℝ × ℝ)), AuditParent H →
    S.card.choose 2 - 3 * (linesOfSize S 3).card ≤
      S.card + 2*S.card*auditEdits S H := @real_edit_bound

-- The unique object is H. Curve, origin, subgroup and translate are existential.
example : ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
    (∃! H : Finset Homogeneous, AuditParent H ∧
      auditEdits S H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
    ∀ K : Finset Homogeneous, AuditParent K →
      D ≤ S.card + 2*S.card*auditEdits S K := @real_C_plus

def auditDistance (S : Finset (ℝ × ℝ)) : ℕ :=
  sInf {d : ℕ | ∃ H, AuditParent H ∧ auditEdits S H = d}

example : ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
    (∃! H, AuditParent H ∧ auditEdits S H = auditDistance S) ∧
    auditDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
    (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (auditDistance S : ℝ) ∧
    1 + (auditDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) := by
  simpa only [editDistance, auditDistance, edits_eq, parent_iff_real,
    RealParent, Translate, AuditParent, auditEdits] using @canonical_distance
example {S : Finset (ℝ × ℝ)} {H K : Finset Homogeneous} (n : 27 ≤ S.card)
    (p : AuditParent H) (q : AuditParent K)
    (a : 3*auditEdits S H < S.card) (b : 3*auditEdits S K < S.card) : H = K := by
  apply third_radius n ((parent_iff_real _).mpr p) ((parent_iff_real _).mpr q)
  · rw [edits_eq]; exact a
  · rw [edits_eq]; exact b
example {S : Finset (ℝ × ℝ)} {H K : Finset Homogeneous} (n : 27 ≤ S.card)
    (p : AuditParent H) (q : AuditParent K) (a : 3*auditEdits S H ≤ S.card) (ne : K ≠ H) :
    S.card ≤ auditEdits S H + 2*auditEdits S K := by
  simpa only [edits_eq,auditEdits] using half_separation n ((parent_iff_real _).mpr p)
    ((parent_iff_real _).mpr q) (by rw [edits_eq]; exact a) ne
#check @Nested.sharp_examples
open Filter Topology Orchard.RealRows.TheoremC.Spectrum
#print Spectrum.decodes
#print Spectrum.model
#print Spectrum.weight
#print Spectrum.cost
#print Spectrum.holes
#print Spectrum.outside
#print Spectrum.lost
#print Spectrum.gained
#print Spectrum.correction
#print Spectrum.Cap
#print Spectrum.destruction
#check @Spectrum.retained_identity
#check @Spectrum.finite_readout
#check @Spectrum.quantization_of_cap
#check @Spectrum.critical

-- No projection bound occurs in the equivalence. The union of destroyed
-- lines is a set difference. In particular, two outsiders never pay twice.
example {P : ℕ → Finset (ℝ × ℝ)}
    (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => (defects (P i) : ℝ) /
      ((P i).card * Real.sqrt (P i).card)) atTop (𝓝 0)) :
    Tendsto (fun i => 2*(defects (P i):ℝ)/(P i).card -
      (Spectrum.weight (P i)+2 : ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun i => ((tripleLines (Orchard.RealRows.TheoremC.retained (P i) (Spectrum.model (P i))) \
      tripleLines (P i)).card : ℝ) / (P i).card) atTop (𝓝 0) :=
  Spectrum.quantization_iff sizes small

#print Spectrum.sites
#print Spectrum.rays
#print Spectrum.incidence
#print Spectrum.Sparse
#print Spectrum.UniformTail
#print Spectrum.PowerBound
#check @Spectrum.incidence_cube
#check @Spectrum.grid_barrier
#check @Spectrum.Shift.translated_factors
#check @Spectrum.Shift.ideal_bound
#check @Spectrum.quantization_criteria

-- Count the affine traces of all three-site projective directions.
-- The third coordinate is used even for points not in the affine chart.
def auditPencil (H : Finset Homogeneous) (p : Point) :=
  let f := fun X : Homogeneous =>
    line p (p.1 + (X.x - X.z*p.1),p.2 + (X.y - X.z*p.2))
  ((H.image f).filter fun l => (H.filter fun X => f X = l).card = 3).card

example (S : Finset Point) {H : Finset Homogeneous} (h : AuditParent H) :
    let A := S.filter fun p => Homogeneous.lift p ∈ H
    let E := S \ A
    let L := (linesOfSize A 3 \ linesOfSize S 3).card
    let I := ∑ p ∈ E, auditPencil H p
    L ≤ I ∧ I ≤ L + E.card * (H \ S.image Homogeneous.lift).card + E.card.choose 2 := by
  dsimp only
  have a := Spectrum.incidence_loss S ((parent_iff_real H).mpr h)
  rw [← Spectrum.ext_card] at a
  exact a

def auditRatio (S : Finset Point) : ℝ :=
  2*((S.card.choose 2 - 3*(linesOfSize S 3).card : ℕ):ℝ)/S.card
def auditAll (f : Finset Point → ℝ) : Prop :=
  ∀ P : ℕ → Finset (ℝ × ℝ), Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i => (((P i).card.choose 2 - 3*(linesOfSize (P i) 3).card : ℕ):ℝ) /
      ((P i).card * Real.sqrt (P i).card)) atTop (𝓝 0) →
    Tendsto (fun i => f (P i)) atTop (𝓝 0)

theorem auditD (S : Finset Point) : S.card.choose 2 - 3*(linesOfSize S 3).card =
    defects S := (raw_defect S).2.1

example : auditAll (fun S => |auditRatio S - round (auditRatio S)|) ↔
    auditAll (fun S => auditRatio S - (Spectrum.weight S + 2 : ℝ)) :=
  by
    simp only [auditAll,auditRatio,auditD]
    exact Spectrum.scalar_iff_weighted

example {P : ℕ → Finset (ℝ × ℝ)}
    (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i =>
      (((P i).card.choose 2 - 3*(linesOfSize (P i) 3).card : ℕ):ℝ)^3 /
      ((P i).card:ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun i => auditRatio (P i) - (Spectrum.weight (P i)+2 : ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, (Spectrum.weight (P i):ℤ) = round (auditRatio (P i))-2 :=
  by
    simp only [auditRatio,auditD] at small ⊢
    exact Spectrum.cube_quantization sizes small

-- Uniform finite result including projective sites, with no chart hypothesis.
example : ∃ C : ℕ, ∀ H : Finset Homogeneous, AuditParent H →
    ∀ p : ℝ × ℝ, Homogeneous.lift p ∉ H → (auditPencil H p)^36 ≤ C * H.card^17 := by
  obtain ⟨C,h⟩ := Spectrum.ray_power
  exact ⟨C,fun H par => h H ((parent_iff_real _).mpr par)⟩

example {B : ℕ → Finset Homogeneous} {X : ℕ → Finset (ℝ × ℝ)} {L : ℝ}
    (sizes : Tendsto (fun i => (B i).card) atTop atTop)
    (ok : ∀ᶠ i in atTop, AuditParent (B i) ∧ ∀ p ∈ X i, Homogeneous.lift p ∉ B i)
    (bound : ∀ᶠ i in atTop, ((X i).card:ℝ) ≤ L * Real.sqrt (B i).card) :
    Tendsto (fun i => ((∑ p ∈ X i, auditPencil (B i) p : ℕ):ℝ)/(B i).card) atTop (𝓝 0) :=
  Spectrum.critical_incidence sizes (ok.mono fun _ h =>
    ⟨(parent_iff_real _).mpr h.1,h.2⟩) bound

#print Spectrum.normalized
#print Spectrum.error
#print Spectrum.Weighted
#print Spectrum.Scalar
#print Spectrum.SparseSum
#check @Spectrum.ray_power
#check @Spectrum.subcritical
example : auditAll (fun S => |auditRatio S - round (auditRatio S)|) := by
  simp only [auditAll,auditRatio,auditD]
  exact Spectrum.scalar

-- Uniqueness is imposed on the edit ball alone, independently of rounding.
def auditClose (S : Finset Point) (H : Finset Homogeneous) :=
  AuditParent H ∧ 3*auditEdits S H < S.card
def auditWeight (S : Finset Point) (H : Finset Homogeneous) :=
  (H \ S.image Homogeneous.lift).card + 2*(S.image Homogeneous.lift \ H).card

example {P : ℕ → Finset (ℝ × ℝ)}
    (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i =>
      (((P i).card.choose 2 - 3*(linesOfSize (P i) 3).card : ℕ):ℝ) /
      ((P i).card * Real.sqrt (P i).card)) atTop (𝓝 0)) :
    ∃ B : ℕ → Finset Homogeneous,
      (∀ᶠ i in atTop, auditClose (P i) (B i) ∧
        (∀ H, auditClose (P i) H → H = B i) ∧
        (auditWeight (P i) (B i):ℤ) = round (auditRatio (P i))-2) ∧
      Tendsto (fun i => auditRatio (P i) - (auditWeight (P i) (B i)+2 : ℝ)) atTop (𝓝 0) := by
  simp only [auditRatio,auditD] at small ⊢
  obtain ⟨a,b⟩ := Spectrum.subcritical sizes small
  obtain ⟨N,u⟩ := Spectrum.model_control
  have h : ∀ᶠ i in atTop, 27 ≤ (P i).card ∧ auditClose (P i) (Spectrum.model (P i)) ∧
      Spectrum.weight (P i) = auditWeight (P i) (Spectrum.model (P i)) := by
    filter_upwards [sizes.eventually (eventually_ge_atTop 27),
      sizes.eventually (eventually_ge_atTop N),
      small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i n l m
    obtain ⟨_,⟨par,e⟩,w,_⟩ := u _ l (le_of_lt m)
    rw [edits_eq] at e
    exact ⟨n,⟨(parent_iff_real _).mp par,e⟩,w⟩
  refine ⟨fun i => Spectrum.model (P i),?_,a.congr' ?_⟩
  · filter_upwards [h,b] with i d r
    rw [d.2.2] at r
    refine ⟨d.2.1,fun H e => ?_,r⟩
    apply third_radius d.1 ((parent_iff_real _).mpr e.1) ((parent_iff_real _).mpr d.2.1.1)
    · rw [edits_eq]; exact e.2
    · rw [edits_eq]; exact d.2.1.2
  filter_upwards [h] with i d
  unfold Spectrum.error
  rw [d.2.2]

-- Projection rigidity, with no FunctionField, GridClosed, Fits, Marked
-- or profileLaw hypothesis in the consumer statement.
#print Orchard.ProjectiveCubic.PencilAxes
#print Orchard.ProjectiveCubic.PencilAxes.slotCoord
#print Orchard.ProjectiveCubic.PencilAxes.param
#print Orchard.ProjectiveCubic.PencilAxes.den
#print Orchard.PencilProfile.cubic
#print Orchard.ProjectiveCubic.PencilAxes.readAt
#print Spectrum.Primitive.rate
#print Spectrum.Mesh.powers
#check @PencilAxes.projection_rigidity
#check @PencilAxes.Joined.grid
#check @Spectrum.Mesh.short_cubic
#check @Spectrum.primitive_descent
#check @Spectrum.Primitive.smooth_obstruction
#check @Spectrum.Primitive.node_obstruction

example {K : Curve} (p : PencilAxes K) (B : Finset (Pt K))
    (closed : ∀ x ∈ B, ∀ y ∈ B, star x y ∈ B)
    (a b : ℝ) (u v : ℝ → ℝ)
    (reg : ∀ t ∈ Set.Ioo a b,
      p.profile.Q.eval t ^ 2 < 4 * p.profile.P.eval t ^ 3)
    (du : ∀ t ∈ Set.Ioo a b, HasDerivAt u
      (3*p.polynomial.lead*Homogeneous.det p.U p.V p.E /
        (p.profile.lower t ^ 2 - p.profile.P.eval t)) t)
    (dv : ∀ t ∈ Set.Ioo a b, HasDerivAt v
      (3*p.polynomial.lead*Homogeneous.det p.U p.V p.E /
        (p.profile.upper t ^ 2 - p.profile.P.eval t)) t)
    (A : MvPolynomial Bool ℝ) (deg : A.totalDegree ≤ 3) (ne : A ≠ 0)
    (rel : ∀ t ∈ Set.Ioo a b,
      MvPolynomial.eval (fun i : Bool => if i then v t else u t) A = 0)
    (s : Finset ℝ) (sub : ∀ t ∈ s, a < t ∧ t < b)
    (secant : ∀ t ∈ s, ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧
      p.den x.rep ≠ 0 ∧ p.den y.rep ≠ 0 ∧
      p.param x.rep = t ∧ p.param y.rep = t) :
    s.card ≤ 770 := by
  refine p.projection_rigidity (B := B) (a := a) (b := b) (u := u) (v := v)
    closed ?_ du dv (fun i => Nat.lt_succ_of_le
      ((MvPolynomial.degreeOf_le_totalDegree A i).trans deg)) ne rel s sub ?_
  · intro t ht
    simpa [PencilProfile.discr, sub_pos] using reg t ht
  intro t ht
  obtain ⟨x,hx,y,hy,n,m,k,i,j⟩ := secant t ht
  exact p.marked_pair hx hy n m k i j

-- Critical bands. Count every complete projective parent with the
-- prescribed cost, without requiring that decoding has already succeeded.
open Orchard.RealRows.TheoremC.Spectrum.Band
#print Band.Realized
#print Band.value
#print Band.values
#print Band.Covers
#print Band.Adjacent
#print Band.Adjusted
#check @Band.critical_band
#check @Band.track
#check @Band.bounds
#check @Band.offset_spectrum
#check @Band.adjacent_iff
#check @Band.continuous_readout

def auditSet (n w : ℕ) : Set ℝ :=
  {x | ∃ S : Finset (ℝ × ℝ), S.card = n ∧
    (∃ B, AuditParent B ∧ auditWeight S B = w) ∧
    x = (((w:ℝ)+2)*n-2*((n.choose 2-3*(linesOfSize S 3).card:ℕ):ℝ))/(w:ℝ)^2}

theorem auditSet_eq (n w : ℕ) : auditSet n w = Band.spectrum n w := by
  ext x
  simp only [auditSet,Band.spectrum,Band.Realized,Band.value,Band.shift,
    parent_iff_real,RealParent,Translate,AuditParent,auditWeight,cost,holes,outside,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S,rfl,b,h⟩
    rw [auditD] at h
    exact ⟨S,⟨rfl,b⟩,h⟩
  rintro ⟨S,⟨rfl,b⟩,h⟩
  exact ⟨S,rfl,b,by rw [auditD];exact h⟩

example {n w : ℕ → ℕ} {L : ℝ} (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    (∀ᶠ i in atTop, (auditSet (n i) (w i)).Nonempty) ∧
    Tendsto (fun i => Metric.hausdorffDist (auditSet (n i) (w i)) (Set.Icc 0 1))
      atTop (𝓝 0) := by
  simp only [auditSet_eq]
  exact Band.model_band lp hn hw

def auditW (S : Finset Point) : ℕ :=
  if h : ∃! H, auditClose S H then auditWeight S (Classical.choose h) else 0

theorem auditW_eq (S : Finset Point) : auditW S = weight S := by
  have b : auditClose S = decodes S := by
    funext H
    simp only [auditClose,decodes,edits_eq,parent_iff_real,RealParent,Translate,AuditParent,auditEdits]
  unfold auditW weight
  simp only [b,auditWeight,cost,holes,outside]

def auditNormal (S : Finset Point) : ℝ :=
  ((S.card.choose 2-3*(linesOfSize S 3).card:ℕ):ℝ)/(S.card*Real.sqrt S.card)

example {L : ℝ} {n : ℕ → ℕ} (lp : 0 < L) (hn : Tendsto n atTop atTop) (x : ℝ) :
    (∃ P : ℕ → Finset (ℝ × ℝ), (∀ i, (P i).card = n i) ∧
      Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => auditRatio (P i) - (auditW (P i)+2:ℝ)) atTop (𝓝 x)) ↔
        -(L^2) ≤ x ∧ x ≤ 0 := by
  simp only [auditNormal,auditRatio,auditD,auditW_eq]
  exact Band.offset_spectrum lp hn x

def auditReads (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ P : ℕ → Finset (ℝ × ℝ), Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (L/2)) →
    ∀ᶠ i in atTop, (auditW (P i):ℤ) = round (auditRatio (P i)+f (auditNormal (P i)))-2

example {L : ℝ} (lp : 0 < L) : auditReads L (fun _ => 0) ↔ L^2 < 1/2 := by
  simpa only [auditReads,auditNormal,auditRatio,auditD,auditW_eq,Band.Reads,Band.Adjusted,
    Band.decode,normalized,Spectrum.scale,zero_mul] using Band.ordinary_readout lp

example {L : ℝ} (lp : 0 < L) : auditReads L (fun t => 2*t^2) ↔ L < 1 := by
  simp only [auditReads,auditNormal,auditRatio,auditD,auditW_eq]
  exact Band.centered_readout lp

example {L : ℝ} (lp : 0 < L) :
    (∃ f : ℝ → ℝ, Continuous f ∧ auditReads L f) ↔ L < 1 := by
  simp only [auditReads,auditNormal,auditRatio,auditD,auditW_eq]
  exact Band.continuous_readout lp

example {n w : ℕ → ℕ} {L : ℝ} (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    (∃ P Q : ℕ → Finset (ℝ × ℝ), (∀ i, (P i).card = n i ∧ (Q i).card = n i) ∧
      (∀ᶠ i in atTop, auditW (P i) = w i ∧ auditW (Q i) = w i + 1) ∧
      Tendsto (fun i => auditRatio (Q i) - auditRatio (P i)) atTop (𝓝 0)) ↔ 1 ≤ L := by
  rw [← Band.adjacent_iff lp hn hw]
  simp only [Band.Adjacent,auditRatio,auditD,auditW_eq]
  constructor <;> rintro ⟨P,Q,a,b,t⟩ <;> refine ⟨P,Q,a,b,?_⟩
  · simp only [fun i => (a i).1,fun i => (a i).2] at t
    exact t
  simp only [fun i => (a i).1,fun i => (a i).2]
  exact t

-- Exact equality of integer observations. No asymptotic equivalence
-- or continuity assumption enters the negative result.
#print Spectrum.Collision.Counts
#print Spectrum.Collision.posPart
#print Spectrum.Collision.punctured
#print Spectrum.Collision.Placed
#print Spectrum.Collision.Reads
#print Spectrum.Collision.centered
#check @Spectrum.Collision.first
#check @Spectrum.Collision.second
#check @Spectrum.Collision.exact_pair
#check @Spectrum.Collision.always_wrong
#check @Spectrum.Collision.decoder_threshold

example (k : ℕ) (hk : 3 ≤ k) :
    let w := 6*k
    let n := w*(w+1)
    ∃ S T : Finset (ℝ × ℝ), S.card = n ∧ T.card = n ∧
      (linesOfSize S 3).card = (linesOfSize T 3).card ∧
      auditW S = w ∧ auditW T = w+1 ∧
      2*(n.choose 2-3*(linesOfSize S 3).card)+3*w = (w+2)*n ∧
      (∃ H, auditClose S H ∧ S.image Homogeneous.lift ⊆ H) ∧
      (∃ K, auditClose T K ∧ T.image Homogeneous.lift ⊆ K) := by
  have real {A : Finset Point} (h : 0 < weight A)
      (sub : A.image Homogeneous.lift ⊆ Spectrum.model A) :
      ∃ H, auditClose A H ∧ A.image Homogeneous.lift ⊆ H := by
    have d : decodes A (Spectrum.model A) := by
      unfold weight at h
      split at h
      · rename_i u
        rw [Spectrum.model,dite_eq_left u]
        exact (Classical.choose_spec u).1
      omega
    refine ⟨_,?_,sub⟩
    simpa only [decodes,edits_eq,parent_iff_real,RealParent,Translate,AuditParent,
      auditClose,auditEdits] using d
  obtain ⟨S,T,s,t,u,v,b,c,_,p,q⟩ := Spectrum.Collision.exact_pair k hk
  dsimp only
  simp only [auditW_eq]
  exact ⟨S,T,s,t,u,v,b,by rw [← s,auditD,s]; exact c,
    real (by omega) p,real (by omega) q⟩

example (F : ℕ → ℕ → ℤ) :
    ∃ P : ℕ → Finset (ℝ × ℝ),
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (1/2)) ∧
      ∀ i, F (P i).card (linesOfSize (P i) 3).card ≠ (auditW (P i):ℤ) := by
  simp only [auditNormal,auditW_eq,auditD]
  obtain ⟨P,n,d,g⟩ := Spectrum.Collision.always_wrong F
  exact ⟨P,n,d,fun i => (g i).2⟩

example {L : ℝ} (p : 0 < L) :
    (∃ F : ℕ → ℕ → ℤ, ∀ P : ℕ → Finset (ℝ × ℝ),
      Tendsto (fun i => (P i).card) atTop atTop →
      Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (L/2)) →
      ∀ᶠ i in atTop, F (P i).card (linesOfSize (P i) 3).card = (auditW (P i):ℤ)) ↔
        L < 1 := by
  simp only [auditNormal,auditW_eq,auditD]
  exact Spectrum.Collision.decoder_threshold p

-- The observation uses all multiplicities at least two. The geometry
-- below quantifies over every real affine line, including undetermined lines.
#print Orchard.highLines
#print Spectrum.Collision.Profile
#print Spectrum.Collision.profile
#print Spectrum.Collision.ReadsProfile
#check @Spectrum.Collision.profile_pairs
#check @Spectrum.Collision.profile_failure
#check @Spectrum.Collision.profile_threshold
#check @Orchard.maximum_from_875
#print Orchard.RealRows.Rigidity.Complete
#print Orchard.RealRows.Second.Optimal
#print Orchard.RealRows.Second.target
#print Orchard.RealRows.Second.bonus
#check @Orchard.RealRows.Rigidity.classification
#check @Orchard.RealRows.Second.noncomplete_maximum

def auditStats (S : Finset (ℝ × ℝ)) (k : {k : ℕ // 2 ≤ k}) :=
  (linesOfSize S k.val).card

def auditSimple (S : Finset (ℝ × ℝ)) :=
  ∀ l : Set (ℝ × ℝ), IsLine l → (S.filter (· ∈ l)).card ≤ 3

example {L : ℝ} (h : 1 ≤ L) :
    ∃ P Q : ℕ → Finset (ℝ × ℝ),
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => (Q i).card) atTop atTop ∧
      Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => auditNormal (Q i)) atTop (𝓝 (L/2)) ∧
      ∀ i, (P i).card = (Q i).card ∧
        (∀ k : ℕ, 2 ≤ k → (linesOfSize (P i) k).card = (linesOfSize (Q i) k).card) ∧
        auditSimple (P i) ∧ auditSimple (Q i) ∧ auditW (P i)+1 = auditW (Q i) := by
  simp only [auditNormal,auditD,auditW_eq]
  obtain ⟨P,Q,p,q,d,e,a⟩ := Spectrum.Collision.profile_pairs h
  refine ⟨P,Q,p,q,d,e,fun i => ?_⟩
  obtain ⟨s,t,u,v,g⟩ := a i
  exact ⟨s,fun k hk => congrFun t ⟨k,hk⟩,Spectrum.Collision.at_most_three u,
    Spectrum.Collision.at_most_three v,g⟩

example : ∃ S T : Finset (ℝ × ℝ),
    S.card = 342 ∧ T.card = 342 ∧ auditSimple S ∧ auditSimple T ∧
    (linesOfSize S 2).card = 3393 ∧ (linesOfSize T 2).card = 3393 ∧
    (linesOfSize S 3).card = 18306 ∧ (linesOfSize T 3).card = 18306 ∧
    auditW S = 18 ∧ auditW T = 19 := by
  obtain ⟨S,T,s,t,a,b,f,u,v,x,y,_⟩ := Spectrum.Collision.example_342
  simp only [auditW_eq]
  exact ⟨S,T,s,t,Spectrum.Collision.at_most_three u,Spectrum.Collision.at_most_three v,
    a,(congrFun f ⟨2,by decide⟩).symm.trans a,b,(congrFun f ⟨3,by decide⟩).symm.trans b,x,y⟩

example {L : ℝ} (p : 0 < L) :
    (∃ F : ℕ → ({k : ℕ // 2 ≤ k} → ℕ) → ℤ,
      ∀ P : ℕ → Finset (ℝ × ℝ), Tendsto (fun i => (P i).card) atTop atTop →
      Tendsto (fun i => auditNormal (P i)) atTop (𝓝 (L/2)) →
      ∀ᶠ i in atTop, F (P i).card (auditStats (P i)) = (auditW (P i):ℤ)) ↔ L < 1 := by
  simp only [auditNormal,auditW_eq,auditD]
  exact Spectrum.Collision.profile_threshold p

end
"""


def sources():
    pending, seen = [ENTRY, EXTRA, ARC, *PUBLIC], set()
    while pending:
        name = pending.pop()
        if name in seen or name == "Std" or name.startswith("Mathlib."):
            continue
        seen.add(name)
        base = TRIPLES.parent if name.startswith("triples.") else ROOT
        path = base / (name.replace(".", "/") + ".lean")
        body = code(path)
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|Lean\.ofReduce\w*)\b", body)
        check(not bad, path, bad)
        pending.extend(re.findall(r"^(?:public )?import\s+(\S+)", body, re.M))
    print("PASS local import closure", len(seen))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    sources()
    subprocess.run(["lake", "--log-level=error", "build", ENTRY, EXTRA, ARC, *PUBLIC], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "scripts/check_phase86.lean"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "scripts/audit_phase86.lean"], cwd=ROOT, check=True)
    commands = ["import " + name for name in PUBLIC] + [
                "import " + ENTRY, "import " + EXTRA, "import " + ARC,
                "open Orchard.RealRows.TheoremC",
                "#print Orchard.Point", "#print Orchard.Collinear",
                "#print Orchard.line", "#print Orchard.lines", "#print Orchard.pointsOn",
                "#print Orchard.linesOfSize", "#print Orchard.defects", "#print Orchard.richCost",
                "#print Orchard.Homogeneous.lift", "#print Orchard.ProjectiveCubic.Normal",
                "#print Orchard.ProjectiveCubic.Smooth", "#print Orchard.ProjectiveCubic.Curve",
                "#print OrchardPlane.Form.full", "#print OrchardPlane.Form.noLine",
                "#print Orchard.ProjectiveCubic.Pt", "#print Orchard.ProjectiveCubic.star",
                "#print Orchard.ProjectiveCubic.Triple", "#print Orchard.CompletionClosed",
                "#print budget", "#print InRange", "#print Parent", "#print Conclusion",
                "#print Statement", "#print Direct", "#print Translate", "#print RealStatement",
                "#print Orchard.defectPairs", "#print Orchard.RealRows.Quantization.Model",
                "#print retained", "#print edits", "#print NearParent", "#print editDistance",
                "#print StatementPlus", "#print RealParent", "#print RealStatementPlus",
                "example : StatementPlus := @theorem_C_plus",
                "example : RealStatementPlus := @real_C_plus",
                "example : Statement ↔ StatementPlus := @statement_iff_plus",
                "example : StatementPlus ↔ RealStatementPlus := @statement_plus_iff_real",
                "#check @theorem_C_plus", "#check @real_C_plus", "#check @canonical_distance",
                "example : PencilGoal := @pencil_goal",
                "example : Statement := @theorem_C",
                "example : Direct := @direct_C",
                "example : RealStatement := @real_C",
                "example : Statement ↔ RealStatement := @statement_iff_real",
                "#check @pencil_goal", "#check @theorem_C", "#check @real_C",
                "example : Statement ↔ Direct := statement_iff_direct",
                "example : ConicGoal → IncidenceGoal → PencilGoal → GridGoal → Statement := conditional_C",
                "example : ConicGoal → BranchGoal → PencilGoal → GridGoal → Statement := conditional_via_branches",
                "example : BranchGoal := branch_goal",
                "example : IncidenceGoal := incidence",
                "example : ConicGoal → PencilGoal → GridGoal → Statement := conditional_three",
                "example : ConicGoal := conic_goal",
                "example : PencilGoal → GridGoal → Statement := conditional_two",
                "example : GridGoal := grid_goal",
                "example : PencilGoal → Statement := conditional_one",
                "#print EventuallyOn", "#print Input", "#print Large", "#print Coordinated",
                "#print linearTriple", "#print uncovered", "#print Vertical",
                "#print PencilGoal", "#print PencilConclusion", "#print GridGoal",
                "#print Overlap", "#print BigGrid", "#print Lattice",
                "#check branch_goal", "#check incidence", "#check conic_goal",
                "#check grid_goal", "#check conditional_one"]
    commands.append(CONSUMER)
    commands.extend("#print axioms " + name for name in NAMES)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input="\n".join(commands) + "\n", encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(
        r"^'((?:Orchard|OrchardAudit86)\.[^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout, re.M)
    check([name for name, _ in reports] == NAMES, "unexpected or missing axiom reports")
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        check(used <= ALLOWED, name, used)
    print("PASS", len(reports), "declarations. Verified subquadratic stability, Theorem C, public targets, the spectrum and full line profiles.")


if __name__ == "__main__":
    main()
