import PhotonicMesh

/-!
# Axiom Audit for PhotonicMesh Formalization

Prints the exact axiom dependencies of every core theorem in the research modules.
All theorems must depend ONLY on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorryAx` and zero custom axioms.
-/

-- Theorem 1: MZI Algebra, Local Dephasing & Markov Reduction
#print axioms PhotonicMesh.B_mat_unitary
#print axioms PhotonicMesh.mziT_unitary
#print axioms PhotonicMesh.theta_generator_decomp
#print axioms PhotonicMesh.sigmaY_exact_conjugation
#print axioms PhotonicMesh.phiDephase_eq_diag
#print axioms PhotonicMesh.sigmaY_vanishes_under_dephasing
#print axioms PhotonicMesh.diagonal_markov_channel
#print axioms PhotonicMesh.markovBlock_doubly_stochastic

#print axioms PhotonicMesh.phiDephase_zero_iff
#print axioms PhotonicMesh.markov_population_difference

-- Theorem 2(a): Unified Integrable α-Diamond Theorem
#print axioms PhotonicMesh.diamondState_eq_exact
#print axioms PhotonicMesh.diamondState_return_prob
#print axioms PhotonicMesh.reck_diamond_return
#print axioms PhotonicMesh.clements_diamond_return

-- Theorems 2(b) & 4(b): Exact Finite-N Reck Formulas & Harmonic Port-Screen Theorem
#print axioms PhotonicMesh.reckState_exact
#print axioms PhotonicMesh.reck_Epi_closed_form
#print axioms PhotonicMesh.harmonic_sq_variance_cancel
#print axioms PhotonicMesh.reck_port_var_closed_form
#print axioms PhotonicMesh.reck_Eport_closed_form

-- Theorem 2(c): Exact Finite-N Clements Boundary-Defect Identity & Cauchy-Toeplitz Closed Form
#print axioms PhotonicMesh.clements_full_col_sum
#print axioms PhotonicMesh.clements_defect_col_sum
#print axioms PhotonicMesh.clementsK_in_causal_diamond
#print axioms PhotonicMesh.clementsK_in_bottom_causal_diamond
#print axioms PhotonicMesh.clements_Epi_closed_form
#print axioms PhotonicMesh.oddHarm_le_half_harm
#print axioms PhotonicMesh.reck_clements_exact_gap

-- Theorem 3(a): Exact Non-Perturbative Reck External-φ Global Gauge Symmetry
#print axioms PhotonicMesh.reckDiag_gauge
#print axioms PhotonicMesh.reckMesh_global_gauge_symmetry
#print axioms PhotonicMesh.reckMesh_exact_port_cancellation
#print axioms PhotonicMesh.reck_phi_ramp_variance

-- Theorem 3(c): Zero-Hardware Achiral (Alternating-Column) Clements Layout
#print axioms PhotonicMesh.mziTLower_gauge_equiv
#print axioms PhotonicMesh.achiral_column_pair_identity

-- Theorem 4(a, c): Haar Port-Screen Orthogonality & Deep L-Layer Cascade Decoupling
#print axioms PhotonicMesh.port_screen_haar_orthogonality
#print axioms PhotonicMesh.port_screen_quadratic_min
#print axioms PhotonicMesh.port_screen_lower_bound
#print axioms PhotonicMesh.HaarTransport.physical_pair_overlap
#print axioms PhotonicMesh.HaarTransport.centered_haar_entry
#print axioms PhotonicMesh.HaarTransport.centered_haar_overlap
#print axioms PhotonicMesh.HaarTransport.independent_gap_overlap
#print axioms PhotonicMesh.HaarTransport.adjacent_overlap
#print axioms PhotonicMesh.deep_cascade_exact_formula
#print axioms PhotonicMesh.deep_cascade_screen_annihilation
#print axioms PhotonicMesh.reck_deep_exact_formula
#print axioms PhotonicMesh.clements_adjacent_twelve

-- Finite covariance bounds and optimal coefficients for fixed screens
#print axioms PhotonicMesh.psd_bump_lower_bound
#print axioms PhotonicMesh.mesoscopic_ballistic_cubic_lb
#print axioms PhotonicMesh.screen_schur_excess
#print axioms PhotonicMesh.screen_schur_optimality
#print axioms PhotonicMesh.rank_q_spectral_lower_bound
#print axioms PhotonicMesh.window_contrast_stability
#print axioms PhotonicMesh.centered_feature_pair
#print axioms PhotonicMesh.column_envelope_upper
#print axioms PhotonicMesh.mesh_light_cone
#print axioms PhotonicMesh.paired_feature_floor
#print axioms PhotonicMesh.screen_estimation_penalty
#print axioms PhotonicMesh.section_drift_determinant

-- Additional checked results for boundary transport, scaling and full screens

-- AlternatingBound
#print axioms PhotonicMesh.Alternating.updateSq
#print axioms PhotonicMesh.Alternating.gate_balance
#print axioms PhotonicMesh.Alternating.sweep_le
#print axioms PhotonicMesh.Alternating.cell_ineq
#print axioms PhotonicMesh.Alternating.side_sum
#print axioms PhotonicMesh.Alternating.oddSweep_bound
#print axioms PhotonicMesh.Alternating.odd_bounds
#print axioms PhotonicMesh.Alternating.reflection_split
#print axioms PhotonicMesh.Alternating.sandwich
#print axioms PhotonicMesh.Alternating.alternating_log_bounds

-- AxisBounds
#print axioms PhotonicMesh.Predict.near_power
#print axioms PhotonicMesh.Predict.radial_ratio
#print axioms PhotonicMesh.Predict.radial_heat
#print axioms PhotonicMesh.Predict.envelope_mono
#print axioms PhotonicMesh.Predict.power_scale
#print axioms PhotonicMesh.Predict.bounded_cost
#print axioms PhotonicMesh.Predict.dense_cost

-- BarCost
#print axioms PhotonicMesh.Predict.side_pos
#print axioms PhotonicMesh.Predict.harmonic_tail
#print axioms PhotonicMesh.Predict.side_sum
#print axioms PhotonicMesh.Predict.charge
#print axioms PhotonicMesh.Predict.column_bound
#print axioms PhotonicMesh.Predict.A_pos
#print axioms PhotonicMesh.Predict.bill_sum

-- BarEvents
#print axioms PhotonicMesh.Predict.cover
#print axioms PhotonicMesh.Predict.within
#print axioms PhotonicMesh.Predict.bad_charge

-- Bellman
#print axioms PhotonicMesh.Screens.bestOn_spec
#print axioms PhotonicMesh.Screens.valid_cons
#print axioms PhotonicMesh.Screens.room
#print axioms PhotonicMesh.Screens.table_optimal
#print axioms PhotonicMesh.Screens.bellman_optimal
#print axioms PhotonicMesh.Screens.edge_sum
#print axioms PhotonicMesh.Screens.feasible_iff

-- BoundaryTransport
#print axioms PhotonicMesh.wallRay_outside
#print axioms PhotonicMesh.wallRay_sweep
#print axioms PhotonicMesh.wall_return
#print axioms PhotonicMesh.wallGram_eq
#print axioms PhotonicMesh.wallEnergy_closed

-- BridgeLaw
#print axioms PhotonicMesh.Bridge.first_moment
#print axioms PhotonicMesh.Bridge.triangular
#print axioms PhotonicMesh.Bridge.second_moment
#print axioms PhotonicMesh.Bridge.bridge_variance
#print axioms PhotonicMesh.Bridge.bridge_floor
#print axioms PhotonicMesh.Bridge.perturbed_bridge

-- BridgeUniform
#print axioms PhotonicMesh.Bridge.U_one
#print axioms PhotonicMesh.Bridge.cum_half
#print axioms PhotonicMesh.Bridge.variance_uniform
#print axioms PhotonicMesh.Bridge.all_offsets
#print axioms PhotonicMesh.Bridge.any_duration

-- ColumnBound
#print axioms PhotonicMesh.Probe.envelope
#print axioms PhotonicMesh.Probe.bounded_kernel
#print axioms PhotonicMesh.Probe.radial_sum
#print axioms PhotonicMesh.Probe.mass_nn
#print axioms PhotonicMesh.Probe.mass_anti
#print axioms PhotonicMesh.Probe.thermal_entry
#print axioms PhotonicMesh.Probe.thermal_upper

-- ConeGeometry
#print axioms PhotonicMesh.Probe.cone_of_local
#print axioms PhotonicMesh.Probe.cone_hot
#print axioms PhotonicMesh.Probe.cone_cold
#print axioms PhotonicMesh.Probe.cone_mass
#print axioms PhotonicMesh.Probe.chip_gauss

-- CutSpaces
#print axioms PhotonicMesh.Screens.cut_perp
#print axioms PhotonicMesh.Screens.separates_of_product
#print axioms PhotonicMesh.Screens.in_window
#print axioms PhotonicMesh.Screens.perp_window
#print axioms PhotonicMesh.Screens.reverse_sep
#print axioms PhotonicMesh.Screens.outside_window
#print axioms PhotonicMesh.Screens.segment_sum

-- Cutoff
#print axioms PhotonicMesh.Probe.cutoff_psd
#print axioms PhotonicMesh.Probe.cutoff_scalar
#print axioms PhotonicMesh.Probe.lag_sum
#print axioms PhotonicMesh.Probe.lag_bound
#print axioms PhotonicMesh.Probe.cutoff_total

-- DenseUpper
#print axioms PhotonicMesh.Predict.cardinal
#print axioms PhotonicMesh.Predict.missed
#print axioms PhotonicMesh.Predict.price_pos
#print axioms PhotonicMesh.Predict.interior
#print axioms PhotonicMesh.Predict.price_total
#print axioms PhotonicMesh.Predict.dense_upper

-- Dissipation
#print axioms PhotonicMesh.Budget.diss_nn
#print axioms PhotonicMesh.Budget.local_variance
#print axioms PhotonicMesh.Budget.one_term
#print axioms PhotonicMesh.Budget.even_bound
#print axioms PhotonicMesh.Budget.odd_bound
#print axioms PhotonicMesh.Budget.three
#print axioms PhotonicMesh.Budget.pair_balance
#print axioms PhotonicMesh.Budget.deterministic
#print axioms PhotonicMesh.Budget.finite_budget

-- ExactScreens
#print axioms PhotonicMesh.Screens.cover_sufficient
#print axioms PhotonicMesh.Screens.cover_necessary
#print axioms PhotonicMesh.Screens.exact_iff_cover
#print axioms PhotonicMesh.Screens.in_staggered
#print axioms PhotonicMesh.Screens.cover_card
#print axioms PhotonicMesh.Screens.unique_minimum

-- ExponentialKernel
#print axioms PhotonicMesh.Probe.subordination
#print axioms PhotonicMesh.Probe.laplace_mixture
#print axioms PhotonicMesh.Probe.scale_pairs
#print axioms PhotonicMesh.Probe.exponential_lower
#print axioms PhotonicMesh.Probe.bessel_mixture

-- FirstLast
#print axioms PhotonicMesh.Bridge.timed_returns
#print axioms PhotonicMesh.Bridge.hop
#print axioms PhotonicMesh.Bridge.extend_past
#print axioms PhotonicMesh.Bridge.fiber_mass
#print axioms PhotonicMesh.Bridge.fiber_pair
#print axioms PhotonicMesh.Bridge.fiber_law

-- GaussianWitness
#print axioms PhotonicMesh.Probe.tilt_ge
#print axioms PhotonicMesh.Probe.gauss_lower
#print axioms PhotonicMesh.Probe.gauss_nonnegative
#print axioms PhotonicMesh.Probe.hot
#print axioms PhotonicMesh.Probe.cold
#print axioms PhotonicMesh.Probe.pair_probe
#print axioms PhotonicMesh.Probe.cubic

-- JointBudget
#print axioms PhotonicMesh.Scale.convert_bulk
#print axioms PhotonicMesh.Scale.all_layouts
#print axioms PhotonicMesh.Scale.rounded_layout

-- KernelMixtures
#print axioms PhotonicMesh.Probe.entry_int
#print axioms PhotonicMesh.Probe.q_integral
#print axioms PhotonicMesh.Probe.pair_integral
#print axioms PhotonicMesh.Probe.mixture_lower
#print axioms PhotonicMesh.Probe.thermal_minorant
#print axioms PhotonicMesh.Probe.thermal_lower

-- LagEnergy
#print axioms PhotonicMesh.Predict.lag_one
#print axioms PhotonicMesh.Predict.row
#print axioms PhotonicMesh.Predict.lag_bound
#print axioms PhotonicMesh.Predict.smooth
#print axioms PhotonicMesh.Predict.regular
#print axioms PhotonicMesh.Predict.heat_pair
#print axioms PhotonicMesh.Predict.heat

-- LowerPack
#print axioms PhotonicMesh.Pack.rmem
#print axioms PhotonicMesh.Pack.out
#print axioms PhotonicMesh.Pack.dual
#print axioms PhotonicMesh.Pack.disjoint_lower
#print axioms PhotonicMesh.Pack.survivors
#print axioms PhotonicMesh.Pack.tiled_lower

-- MeshScaling
#print axioms PhotonicMesh.Probe.frame_identity
#print axioms PhotonicMesh.Probe.pair_le
#print axioms PhotonicMesh.Probe.mix_nn
#print axioms PhotonicMesh.Probe.laplace_nn
#print axioms PhotonicMesh.Probe.gaussian_bounds
#print axioms PhotonicMesh.Probe.exponential_bounds
#print axioms PhotonicMesh.Probe.thermal_bounds

-- OneTurn
#print axioms PhotonicMesh.Turn.corners
#print axioms PhotonicMesh.Turn.tent
#print axioms PhotonicMesh.Turn.increment
#print axioms PhotonicMesh.Turn.half_tent
#print axioms PhotonicMesh.Turn.gaussian_rectangle

-- Optimum
#print axioms PhotonicMesh.Scale.attained
#print axioms PhotonicMesh.Scale.joint

-- PredictGap
#print axioms PhotonicMesh.Predict.bypass
#print axioms PhotonicMesh.Predict.split_charge
#print axioms PhotonicMesh.Predict.gap
#print axioms PhotonicMesh.Predict.total_rate

-- RayDecoder
#print axioms PhotonicMesh.Predict.missed_bound
#print axioms PhotonicMesh.Predict.exact_until_turn
#print axioms PhotonicMesh.Predict.construct

-- ReturnBridge
#print axioms PhotonicMesh.Bridge.pp
#print axioms PhotonicMesh.Bridge.Up
#print axioms PhotonicMesh.Bridge.Us
#print axioms PhotonicMesh.Bridge.double
#print axioms PhotonicMesh.Bridge.cum_conv
#print axioms PhotonicMesh.Bridge.triple
#print axioms PhotonicMesh.Bridge.cum_lower
#print axioms PhotonicMesh.Bridge.variance_floor
#print axioms PhotonicMesh.Bridge.survival

-- ScaleFactors
#print axioms PhotonicMesh.Scale.dimensions
#print axioms PhotonicMesh.Scale.logs
#print axioms PhotonicMesh.Scale.harmonic_factor
#print axioms PhotonicMesh.Scale.largeEnough
#print axioms PhotonicMesh.Scale.upper
#print axioms PhotonicMesh.Scale.thermal_dominates

-- ScaleKernels
#print axioms PhotonicMesh.Scale.regular_positive
#print axioms PhotonicMesh.Scale.gauss_floor
#print axioms PhotonicMesh.Scale.exp_floor
#print axioms PhotonicMesh.Scale.heat_floor

-- ScreenInnovation
#print axioms PhotonicMesh.Screens.gain_step
#print axioms PhotonicMesh.Screens.chain_score
#print axioms PhotonicMesh.Screens.rectangle_bound

-- ScreenSchedule
#print axioms PhotonicMesh.Predict.single
#print axioms PhotonicMesh.Predict.join
#print axioms PhotonicMesh.Predict.best
#print axioms PhotonicMesh.Predict.free
#print axioms PhotonicMesh.Predict.forward
#print axioms PhotonicMesh.Predict.paste
#print axioms PhotonicMesh.Predict.chain

-- SpacingUpper
#print axioms PhotonicMesh.Predict.decoder_cost
#print axioms PhotonicMesh.Predict.spacing_upper
#print axioms PhotonicMesh.Predict.rounded

-- ThermalIncrement
#print axioms PhotonicMesh.Heat.inv_tail
#print axioms PhotonicMesh.Heat.additive_lower
#print axioms PhotonicMesh.Heat.additive_bounds
#print axioms PhotonicMesh.Heat.increment_bound

-- ThermalMass
#print axioms PhotonicMesh.Heat.wpos
#print axioms PhotonicMesh.Heat.cap
#print axioms PhotonicMesh.Heat.weight_int
#print axioms PhotonicMesh.Heat.log_segment
#print axioms PhotonicMesh.Heat.inv_integrable
#print axioms PhotonicMesh.Heat.mass_upper
#print axioms PhotonicMesh.Heat.mass_lower
#print axioms PhotonicMesh.Heat.normalization
#print axioms PhotonicMesh.Heat.log_sum
#print axioms PhotonicMesh.Heat.column_mass

-- TurnBand
#print axioms PhotonicMesh.Turn.area
#print axioms PhotonicMesh.Turn.full_tent
#print axioms PhotonicMesh.Turn.band
#print axioms PhotonicMesh.Turn.exponential_tent
#print axioms PhotonicMesh.Turn.thermal_tent

-- TurnEnergy
#print axioms PhotonicMesh.Route.start_big
#print axioms PhotonicMesh.Route.slice
#print axioms PhotonicMesh.Route.combine
#print axioms PhotonicMesh.Route.gram_energy
#print axioms PhotonicMesh.Route.energy
#print axioms PhotonicMesh.Route.cancel
#print axioms PhotonicMesh.Route.rectangle

-- TurnGlobal
#print axioms PhotonicMesh.Route.local_lower
#print axioms PhotonicMesh.Route.bulk_lower
#print axioms PhotonicMesh.Route.gaussian_price
#print axioms PhotonicMesh.Route.laplace_price
#print axioms PhotonicMesh.Route.thermal_price

-- TurnPacking
#print axioms PhotonicMesh.Route.in_event
#print axioms PhotonicMesh.Route.fee_sum
#print axioms PhotonicMesh.Route.pay_role
#print axioms PhotonicMesh.Route.pay_window

-- TurnPaths
#print axioms PhotonicMesh.Route.band
#print axioms PhotonicMesh.Route.itinerary
#print axioms PhotonicMesh.Route.geometric_floor
#print axioms PhotonicMesh.Route.ray_floor
#print axioms PhotonicMesh.Route.base_inj
#print axioms PhotonicMesh.Route.injective

-- WallFreeze
#print axioms PhotonicMesh.Bridge.rsq
#print axioms PhotonicMesh.Bridge.expo_close
#print axioms PhotonicMesh.Bridge.gauss_close
#print axioms PhotonicMesh.Bridge.near_wall
#print axioms PhotonicMesh.Bridge.freeze
#print axioms PhotonicMesh.Bridge.local_wall

-- WallGlobal
#print axioms PhotonicMesh.Pack.realize
#print axioms PhotonicMesh.Pack.wall_price
#print axioms PhotonicMesh.Pack.room_for_blocks
#print axioms PhotonicMesh.Pack.wall_lower
#print axioms PhotonicMesh.Pack.wall_spacing

-- WallPartition
#print axioms PhotonicMesh.Bridge.bounds
#print axioms PhotonicMesh.Bridge.first_iff
#print axioms PhotonicMesh.Bridge.last_iff
#print axioms PhotonicMesh.Bridge.count_eq
#print axioms PhotonicMesh.Bridge.sum_group
#print axioms PhotonicMesh.Bridge.slice_floor
#print axioms PhotonicMesh.Bridge.partition_floor

-- WallWindow
#print axioms PhotonicMesh.Bridge.U_harm
#print axioms PhotonicMesh.Bridge.log_U
#print axioms PhotonicMesh.Bridge.U_sum
#print axioms PhotonicMesh.Bridge.raw_moments
#print axioms PhotonicMesh.Bridge.raw_bounds
#print axioms PhotonicMesh.Bridge.hit_pos
#print axioms PhotonicMesh.Bridge.window_floor

-- Additional public identities and helper lemmas
#print axioms PhotonicMesh.clementsDefectGram_eq
#print axioms PhotonicMesh.diagExp_mul
#print axioms PhotonicMesh.diagExp_zero
#print axioms PhotonicMesh.embed2x2_comm_diagExp
#print axioms PhotonicMesh.harm_succ
#print axioms PhotonicMesh.harm_zero
#print axioms PhotonicMesh.oddHarm_le_harm_add_one
#print axioms PhotonicMesh.oddHarm_succ
#print axioms PhotonicMesh.oddHarm_zero
#print axioms PhotonicMesh.phaseDiag_unitary
#print axioms PhotonicMesh.prefixPhase_comm_embed_ge
#print axioms PhotonicMesh.prefixPhase_comm_embed_lt
#print axioms PhotonicMesh.prefixPhase_comm_reckDiag
#print axioms PhotonicMesh.prefixPhase_comm_reckMesh
#print axioms PhotonicMesh.sum_harm
#print axioms PhotonicMesh.sum_harm_sq
#print axioms PhotonicMesh.sum_id_mul_harm
#print axioms PhotonicMesh.sum_id_rat
#print axioms PhotonicMesh.sum_inv_succ
#print axioms PhotonicMesh.sum_sq_rat

-- UniformBudget
#print axioms PhotonicMesh.Scale.dissipation
#print axioms PhotonicMesh.Scale.uniform_wall
#print axioms PhotonicMesh.Scale.uniform_smooth
#print axioms PhotonicMesh.Scale.dense_comparison

-- Accounting
#print axioms PhotonicMesh.Budget.sum_pairs
#print axioms PhotonicMesh.Budget.column
#print axioms PhotonicMesh.Budget.telescope
#print axioms PhotonicMesh.Budget.accounting

-- Brickwork
#print axioms PhotonicMesh.Device.pair_mass
#print axioms PhotonicMesh.Device.column_mass
#print axioms PhotonicMesh.Device.all_kernels

-- BudgetConnection
#print axioms PhotonicMesh.Budget.lift_energy
#print axioms PhotonicMesh.Budget.before
#print axioms PhotonicMesh.Budget.charged
#print axioms PhotonicMesh.Budget.propagation
#print axioms PhotonicMesh.Budget.path_increment
#print axioms PhotonicMesh.Budget.loss_eq_risk
#print axioms PhotonicMesh.Budget.path_floor

-- ClementsPaths
#print axioms PhotonicMesh.Budget.block_action
#print axioms PhotonicMesh.Budget.conservation
#print axioms PhotonicMesh.Budget.expand_step
#print axioms PhotonicMesh.Budget.actual_columns
#print axioms PhotonicMesh.Budget.clements_floor

-- FlatWord
#print axioms PhotonicMesh.Sorting.pre_next
#print axioms PhotonicMesh.Sorting.pre_same
#print axioms PhotonicMesh.Sorting.exchange
#print axioms PhotonicMesh.Sorting.propagate
#print axioms PhotonicMesh.Sorting.vanish
#print axioms PhotonicMesh.Sorting.contrast_left
#print axioms PhotonicMesh.Sorting.contrast_mid
#print axioms PhotonicMesh.Sorting.contrast_right
#print axioms PhotonicMesh.Sorting.kill
#print axioms PhotonicMesh.Sorting.submul
#print axioms PhotonicMesh.Sorting.pass_const
#print axioms PhotonicMesh.Sorting.preserves_zero
#print axioms PhotonicMesh.Sorting.centered
#print axioms PhotonicMesh.Sorting.flat

-- LossAverage
#print axioms PhotonicMesh.Loss.compact_mean
#print axioms PhotonicMesh.Loss.averaged

-- LossProduct
#print axioms PhotonicMesh.Loss.ideal
#print axioms PhotonicMesh.Loss.product_derivative
#print axioms PhotonicMesh.Loss.scaled
#print axioms PhotonicMesh.Loss.loss_duality

-- LossSecant
#print axioms PhotonicMesh.Loss.rate_cont
#print axioms PhotonicMesh.Loss.rate_id
#print axioms PhotonicMesh.Loss.at_zero
#print axioms PhotonicMesh.Loss.factorization
#print axioms PhotonicMesh.Loss.continuity

-- MeshMoment
#print axioms PhotonicMesh.Sample.const_avg
#print axioms PhotonicMesh.Sample.block_pair
#print axioms PhotonicMesh.Sample.perm_lift
#print axioms PhotonicMesh.Sample.gate_pull
#print axioms PhotonicMesh.Sample.mesh_pull
#print axioms PhotonicMesh.Sample.screen_overlap

-- OpticalPaths
#print axioms PhotonicMesh.Sample.real_mass
#print axioms PhotonicMesh.Sample.real_nonneg
#print axioms PhotonicMesh.Sample.real_expand
#print axioms PhotonicMesh.Sample.lin
#print axioms PhotonicMesh.Sample.mass
#print axioms PhotonicMesh.Sample.ones
#print axioms PhotonicMesh.Sample.nonneg
#print axioms PhotonicMesh.Sample.sweeps
#print axioms PhotonicMesh.Sample.sweep_matches
#print axioms PhotonicMesh.Sample.integrated_pair
#print axioms PhotonicMesh.Sample.integrated_cost

-- PathBalance
#print axioms PhotonicMesh.Rays.push_dual
#print axioms PhotonicMesh.Rays.prefix_overlap
#print axioms PhotonicMesh.Rays.command_norm
#print axioms PhotonicMesh.Rays.path_balance

-- PhysicalFrame
#print axioms PhotonicMesh.Device.expand
#print axioms PhotonicMesh.Device.centered_gram
#print axioms PhotonicMesh.Device.distinct
#print axioms PhotonicMesh.Device.split_sum
#print axioms PhotonicMesh.Device.fixed_program

-- PhysicalGram
#print axioms PhotonicMesh.Device.diag_mask
#print axioms PhotonicMesh.Device.self_mask
#print axioms PhotonicMesh.Device.stochastic
#print axioms PhotonicMesh.Device.overlap
#print axioms PhotonicMesh.Device.unitary_prefix
#print axioms PhotonicMesh.Device.diag_sum
#print axioms PhotonicMesh.Device.wallsum
#print axioms PhotonicMesh.Device.physical_cone
#print axioms PhotonicMesh.Device.physical_gram

-- ProductLaw
#print axioms PhotonicMesh.Sample.avg_sum
#print axioms PhotonicMesh.Sample.avg_coeff
#print axioms PhotonicMesh.Sample.gate_continuous
#print axioms PhotonicMesh.Sample.sandwich
#print axioms PhotonicMesh.Sample.product_integral
#print axioms PhotonicMesh.Sample.optical_to_markov

-- RaySpace
#print axioms PhotonicMesh.Rays.next
#print axioms PhotonicMesh.Rays.same
#print axioms PhotonicMesh.Rays.compose
#print axioms PhotonicMesh.Rays.marginal
#print axioms PhotonicMesh.Rays.moments
#print axioms PhotonicMesh.Rays.two_cuts
#print axioms PhotonicMesh.Rays.by_rails
#print axioms PhotonicMesh.Rays.path_separation
#print axioms PhotonicMesh.Rays.full_cut
#print axioms PhotonicMesh.Rays.path_cost

-- Reversal
#print axioms PhotonicMesh.Sorting.join
#print axioms PhotonicMesh.Sorting.boundary
#print axioms PhotonicMesh.Sorting.crossing
#print axioms PhotonicMesh.Sorting.bypass
#print axioms PhotonicMesh.Sorting.column_wiring
#print axioms PhotonicMesh.Sorting.rectangle_wiring
#print axioms PhotonicMesh.Sorting.rectangle_flat
#print axioms PhotonicMesh.Sorting.diagonal_wiring
#print axioms PhotonicMesh.Sorting.triangle_wiring
#print axioms PhotonicMesh.Sorting.geometric_twirl

-- RussellMoment
#print axioms PhotonicMesh.Sample.constant
#print axioms PhotonicMesh.Sample.fourier
#print axioms PhotonicMesh.Sample.dephase
#print axioms PhotonicMesh.Sample.angle_sq
#print axioms PhotonicMesh.Sample.sample_mean
#print axioms PhotonicMesh.Sample.mzi_mean

-- Twirl
#print axioms PhotonicMesh.Sample.align_step
#print axioms PhotonicMesh.Sample.align_word
#print axioms PhotonicMesh.Sample.flat_population
#print axioms PhotonicMesh.Sample.wash_entry
#print axioms PhotonicMesh.Sample.output_mean
#print axioms PhotonicMesh.Sample.sampler_twirl
#print axioms PhotonicMesh.Sample.sampler_gap

-- UpperArm
#print axioms PhotonicMesh.Upper.step
#print axioms PhotonicMesh.Upper.path
#print axioms PhotonicMesh.Upper.ramp_moments
#print axioms PhotonicMesh.Upper.cap_test
#print axioms PhotonicMesh.Upper.cap_overlap
#print axioms PhotonicMesh.Upper.profile_energy
#print axioms PhotonicMesh.Upper.endpoint_norms
#print axioms PhotonicMesh.Upper.cap_mean
#print axioms PhotonicMesh.Upper.ramp_cross
#print axioms PhotonicMesh.Upper.uncorrected
#print axioms PhotonicMesh.Upper.optimal_ports
#print axioms PhotonicMesh.Upper.minimum

-- UpperLaw
#print axioms PhotonicMesh.Upper.cone_weights
#print axioms PhotonicMesh.Upper.walls
#print axioms PhotonicMesh.Upper.ends
#print axioms PhotonicMesh.Upper.square_value
#print axioms PhotonicMesh.Upper.shift_zero
#print axioms PhotonicMesh.Upper.phase_to_square
#print axioms PhotonicMesh.Upper.external_phase
#print axioms PhotonicMesh.Upper.external_ports

-- WeakLoss
#print axioms PhotonicMesh.Loss.ov_self
#print axioms PhotonicMesh.Loss.ov_shift
#print axioms PhotonicMesh.Loss.power_shift
#print axioms PhotonicMesh.Loss.determinant
#print axioms PhotonicMesh.Loss.cont_power
#print axioms PhotonicMesh.Loss.cont_ov
#print axioms PhotonicMesh.Loss.weak_loss
#print axioms PhotonicMesh.Loss.weak_phase

-- Inspect the imported kernel declarations, including private proofs and
-- automatically generated auxiliary declarations, independently of the list.
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofCount : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PhotonicMesh).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        declarations := declarations + 1
        if let .thmInfo _ := ci then proofCount := proofCount + 1
        for ax in (← collectAxioms ci.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unapproved dependency {ax} in {ci.name}"
  logInfo m!"Kernel dependency scan: {modules} modules, {declarations} declarations, {proofCount} proof entries"
