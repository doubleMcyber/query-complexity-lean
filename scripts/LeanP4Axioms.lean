import QueryComplexityLean.Paper4.TheoremB
import QueryComplexityLean.Paper4.OneTwoBridge
import QueryComplexityLean.Paper4.OneTwoRelaxed
import QueryComplexityLean.Paper4.PartialLimit
import QueryComplexityLean.Paper4.PartialDepth
import QueryComplexityLean.Paper4.PartialLV
import QueryComplexityLean.Paper4.RowGaps

/-! Axiom report for every declaration in the modules added by the lean_p4_1224 session
(2026-12-24): `Paper4.TheoremB`, `Paper4.OneTwoBridge`, `Paper4.OneTwoRelaxed`,
`Paper4.PartialLimit`, `Paper4.PartialDepth`, `Paper4.PartialLV` and `Paper4.RowGaps`. -/

-- TheoremB
#print axioms Paper.ThmB.rounds
#print axioms Paper.ThmB.Approx
#print axioms Paper.ThmB.of_hausdorff
#print axioms Paper.ThmB.limit_point
#print axioms Paper.ThmB.times
#print axioms Paper.ThmB.V
#print axioms Paper.ThmB.depth
#print axioms Paper.ThmB.times_bdd
#print axioms Paper.ThmB.floor_of_le
#print axioms Paper.ThmB.error_lower
#print axioms Paper.ThmB.error_upper_point
#print axioms Paper.ThmB.error_upper
#print axioms Paper.ThmB.error_limit
#print axioms Paper.ThmB.hitTimes
#print axioms Paper.ThmB.VR
#print axioms Paper.ThmB.OuterLimit
#print axioms Paper.ThmB.Crossing
#print axioms Paper.ThmB.zero_lower
#print axioms Paper.ThmB.zero_upper
#print axioms Paper.ThmB.zdepth
#print axioms Paper.ThmB.zero_limit

-- OneTwoBridge
#print axioms Paper.OneTwo.Model.Input
#print axioms Paper.OneTwo.Model.marked
#print axioms Paper.OneTwo.Model.findAnswers
#print axioms Paper.OneTwo.Model.SetLasVegas
#print axioms Paper.OneTwo.Model.findOneOpt
#print axioms Paper.OneTwo.Model.channel_transport
#print axioms Paper.OneTwo.Model.single
#print axioms Paper.OneTwo.Model.toItem
#print axioms Paper.OneTwo.Model.toItem_symm
#print axioms Paper.OneTwo.Model.relab
#print axioms Paper.OneTwo.Model.relab_apply
#print axioms Paper.OneTwo.Model.relab2
#print axioms Paper.OneTwo.Model.relab2_apply
#print axioms Paper.OneTwo.Model.relab3
#print axioms Paper.OneTwo.Model.relab3_apply
#print axioms Paper.OneTwo.Model.sc
#print axioms Paper.OneTwo.Model.norm_sc_sq
#print axioms Paper.OneTwo.Model.restrict
#print axioms Paper.OneTwo.Model.call_restrict
#print axioms Paper.OneTwo.Model.split_restrict
#print axioms Paper.OneTwo.Model.restrict_lv
#print axioms Paper.OneTwo.Model.lowerSeq
#print axioms Paper.OneTwo.Model.findOne_lower
#print axioms Paper.OneTwo.Model.findOneOpt_lower
#print axioms Paper.OneTwo.Model.lower_seq_limit
#print axioms Paper.OneTwo.Model.findOneOpt_eventually
#print axioms Paper.OneTwo.Model.lower_bound_model

-- OneTwoRelaxed
#print axioms Paper.OneTwo.Relaxed.copies
#print axioms Paper.OneTwo.Relaxed.coords
#print axioms Paper.OneTwo.Relaxed.Cp
#print axioms Paper.OneTwo.Relaxed.Co
#print axioms Paper.OneTwo.Relaxed.S
#print axioms Paper.OneTwo.Relaxed.Data
#print axioms Paper.OneTwo.Relaxed.s00
#print axioms Paper.OneTwo.Relaxed.s01
#print axioms Paper.OneTwo.Relaxed.s10
#print axioms Paper.OneTwo.Relaxed.s11
#print axioms Paper.OneTwo.Relaxed.t11
#print axioms Paper.OneTwo.Relaxed.t2
#print axioms Paper.OneTwo.Relaxed.o1
#print axioms Paper.OneTwo.Relaxed.o1'
#print axioms Paper.OneTwo.Relaxed.ind
#print axioms Paper.OneTwo.Relaxed.edge
#print axioms Paper.OneTwo.Relaxed.gen
#print axioms Paper.OneTwo.Relaxed.ind_none
#print axioms Paper.OneTwo.Relaxed.gen_parked
#print axioms Paper.OneTwo.Relaxed.sum_co0
#print axioms Paper.OneTwo.Relaxed.sum_co1
#print axioms Paper.OneTwo.Relaxed.Psd
#print axioms Paper.OneTwo.Relaxed.Cone
#print axioms Paper.OneTwo.Relaxed.init
#print axioms Paper.OneTwo.Relaxed.mass1
#print axioms Paper.OneTwo.Relaxed.mass2
#print axioms Paper.OneTwo.Relaxed.Traj
#print axioms Paper.OneTwo.Relaxed.Jrel
#print axioms Paper.OneTwo.Relaxed.sum_ind
#print axioms Paper.OneTwo.Relaxed.edge_diag
#print axioms Paper.OneTwo.Relaxed.gen_diag
#print axioms Paper.OneTwo.Relaxed.orbit_one
#print axioms Paper.OneTwo.Relaxed.psd_diag
#print axioms Paper.OneTwo.Relaxed.Traj.gc_zero
#print axioms Paper.OneTwo.Relaxed.Traj.gc_start
#print axioms Paper.OneTwo.Relaxed.p3
#print axioms Paper.OneTwo.Relaxed.y3
#print axioms Paper.OneTwo.Relaxed.g3
#print axioms Paper.OneTwo.Relaxed.lip_two
#print axioms Paper.OneTwo.Relaxed.Traj.flow
#print axioms Paper.OneTwo.Relaxed.target_limit
#print axioms Paper.OneTwo.Relaxed.orbit_cost
#print axioms Paper.OneTwo.Relaxed.jrel_ge_gamma

-- PartialLimit
#print axioms Paper.Partial.Limit.D
#print axioms Paper.Partial.Limit.RN
#print axioms Paper.Partial.Limit.σ
#print axioms Paper.Partial.Limit.R
#print axioms Paper.Partial.Limit.Δ
#print axioms Paper.Partial.Limit.Tstar
#print axioms Paper.Partial.Limit.R_closed
#print axioms Paper.Partial.Limit.Δ_compact
#print axioms Paper.Partial.Limit.mirror
#print axioms Paper.Partial.Limit.bitExact_iff_reach
#print axioms Paper.Partial.Limit.RN_sub
#print axioms Paper.Partial.Limit.RN_mono
#print axioms Paper.Partial.Limit.RN_star
#print axioms Paper.Partial.Limit.σ_pos
#print axioms Paper.Partial.Limit.RN'
#print axioms Paper.Partial.Limit.RN'_eventually
#print axioms Paper.Partial.Limit.start_mem_Δ
#print axioms Paper.Partial.Limit.RN'_sub
#print axioms Paper.Partial.Limit.RN'_mono
#print axioms Paper.Partial.Limit.RN'_star
#print axioms Paper.Partial.Limit.TheoremBa
#print axioms Paper.Partial.Limit.approx
#print axioms Paper.Partial.Limit.Tstar_eq
#print axioms Paper.Partial.Limit.exact_depth_lower
#print axioms Paper.Partial.Limit.exact_depth_limit
#print axioms Paper.Partial.Limit.errP
#print axioms Paper.Partial.Limit.errP_continuous
#print axioms Paper.Partial.Limit.readout_error
#print axioms Paper.Partial.Limit.err_zero_iff
#print axioms Paper.Partial.Limit.Teps
#print axioms Paper.Partial.Limit.error_depth_limit

-- PartialDepth
#print axioms Paper.Partial.Depth.query_eq_dir
#print axioms Paper.Partial.Depth.reflM_eq_reflect
#print axioms Paper.Partial.Depth.reflM_query
#print axioms Paper.Partial.Depth.dir_round
#print axioms Paper.Partial.Depth.reach_iff
#print axioms Paper.Partial.Depth.reach_iff_depths
#print axioms Paper.Partial.Depth.bitExact_iff_depths
#print axioms Paper.Partial.Depth.Tstar_eq
#print axioms Paper.Partial.Depth.exact_depth_bounds
#print axioms Paper.Partial.Depth.exact_depth_limit_bit
#print axioms Paper.Partial.Depth.exact_depth_limit_bit'
#print axioms Paper.Partial.Depth.VR_eq

-- PartialLV
#print axioms Paper.Partial.LV.exact_cost
#print axioms Paper.Partial.LV.expected_le
#print axioms Paper.Partial.LV.expected_nonneg
#print axioms Paper.Partial.LV.bitExact_Tstar
#print axioms Paper.Partial.LV.expected_le_Tstar
#print axioms Paper.Partial.LV.expected_finite
#print axioms Paper.Partial.LV.expected_toReal_le
#print axioms Paper.Partial.LV.expected_limsup

-- RowGaps
#print axioms Paper.RowGaps.OneTwoGap
#print axioms Paper.RowGaps.onetwo_of_gap
#print axioms Paper.RowGaps.onetwo_gap_lower
#print axioms Paper.RowGaps.PartialEpsGap
#print axioms Paper.RowGaps.PartialLVGap
#print axioms Paper.RowGaps.partial_of_gaps
