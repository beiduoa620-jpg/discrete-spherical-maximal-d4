import Odd4

/-!
This file is a client of the compiled library. It contains no proof
declarations. First inspect the question and conclusions, then use the
kernel's dependency traversal on each result and its supporting estimates.
-/

#print Odd4.Question.squaredLength
#print Odd4.Question.points
#print Odd4.Question.average
#print Odd4.Question.M
#print Odd4.Question.Endpoint
#print Odd4.Question.K
#print Odd4.Question.Dual
#print Odd4.Weak22
#print Odd4.LinearizedTrim
#print Odd4.TrimmedStrong
#check Odd4.Question.answer
#check Odd4.theorem_1_1
#check Odd4.corollary_1_2_weak
#check Odd4.corollary_1_2_strong
#check Odd4.Weighted.theorem_17_1
#print Odd4.Weighted.Comparable
#print Odd4.Weighted.StrongActual
#print Odd4.Weighted.WeakActual
#print Odd4.Weighted.SequenceSum
#print Odd4.Weighted.SequenceWeak

-- Targets of the external check
#print axioms Odd4.Question.answer
#print axioms Odd4.Question.M_bdd
#print axioms Odd4.Question.points_finite
#print axioms Odd4.Question.r4_pos
#print axioms Odd4.Question.equivalence
#print axioms Odd4.Question.dual_answer
#print axioms Odd4.Question.admissible_dual
#print axioms Odd4.linearized_trim
#print axioms Odd4.theorem_1_1
#print axioms Odd4.oddEndpoint
#print axioms Odd4.corollary_1_2_weak
#print axioms Odd4.corollary_1_2_strong
#print axioms Odd4.trim_delta
#print axioms Odd4.odd_delta_not_summable
#print axioms Odd4.delta_subcritical
#print axioms Odd4.Dyadic.sharp_growth
#print axioms Odd4.Weighted.theorem_17_1
#print axioms Odd4.Weighted.classes_sharp
#print axioms Odd4.Weighted.maximal_eq_positive
#print axioms Odd4.Weighted.unrestricted_delta
#print axioms Odd4.Levels.fixed_radius
#print axioms Odd4.Levels.estimate
#print axioms Odd4.Assembly.eventually_ready
#print axioms Odd4.Geometry.geometry
#print axioms Odd4.Recovery.recovery
#print axioms Odd4.Low.global_estimate
#print axioms Odd4.Low.high_input_estimate
#print axioms Odd4.Delta.avg_split
#print axioms Odd4.Question.dual_of_weak22
#print axioms Odd4.Question.weak22_of_dual
#print axioms Odd4.Cover.real_cover
#print axioms Odd4.Cover.paper_chain
#print axioms Odd4.RationalMaps.lemma10_1
#print axioms Odd4.Finite.V_polynomial
#print axioms Odd4.Direction.estimate
#print axioms Odd4.Large.transfer
#print axioms Odd4.RationalMaps.rank_eq
#print axioms Odd4.RationalMaps.lemma10_1_jacobian
#print axioms Odd4.RationalMaps.lemma10_1_explicit
#print axioms Odd4.Cover.cover_three_quarters

-- Supporting lemmas and estimates
#print axioms Odd4.Assembly.box_estimate
#print axioms Odd4.Assembly.finite_of_global
#print axioms Odd4.Assembly.high_L
#print axioms Odd4.Assembly.low_level
#print axioms Odd4.Assembly.nonconstant_piece
#print axioms Odd4.Assembly.rate_summable
#print axioms Odd4.Assembly.remainder_sum
#print axioms Odd4.Assembly.sum_tiled
#print axioms Odd4.Assembly.tiled
#print axioms Odd4.Cover.chain
#print axioms Odd4.Cover.paperHeight_dyadic
#print axioms Odd4.Delta.coarse_sum
#print axioms Odd4.Delta.delta_raw
#print axioms Odd4.Delta.sample_bounds
#print axioms Odd4.Delta.weight_laws
#print axioms Odd4.Direction.Normal.exceptional_mass
#print axioms Odd4.Direction.decompose
#print axioms Odd4.Direction.normal_exists
#print axioms Odd4.Direction.retained_block
#print axioms Odd4.Finite.V_energy
#print axioms Odd4.Finite.V_fixed_composite
#print axioms Odd4.Finite.V_plane
#print axioms Odd4.Finite.V_plane_crt
#print axioms Odd4.Finite.V_polynomial_prime
#print axioms Odd4.Finite.graph_domination
#print axioms Odd4.Large.local_avg
#print axioms Odd4.Large.sum_rows
#print axioms Odd4.Levels.Scale.constant_cost
#print axioms Odd4.Levels.Scale.count_fixed
#print axioms Odd4.Levels.Scale.polynomial_cost
#print axioms Odd4.Low.C_energy_le
#print axioms Odd4.Low.D_energy
#print axioms Odd4.Low.G_odd
#print axioms Odd4.Low.coeff_harmonic
#print axioms Odd4.Low.coeff_uniform
#print axioms Odd4.Low.count_gaussian
#print axioms Odd4.Low.kernel_eq_of_support
#print axioms Odd4.Question.M_eq
#print axioms Odd4.Question.average_eq
#print axioms Odd4.Question.dual_implies_weak
#print axioms Odd4.Question.endpoint_iff
#print axioms Odd4.Question.weak_implies_dual
#print axioms Odd4.RationalMaps.exception_bound
#print axioms Odd4.RationalMaps.fibre_bound
#print axioms Odd4.RationalMaps.image_bound
#print axioms Odd4.Recovery.line_quadratic
#print axioms Odd4.Sieve.H_power_le
#print axioms Odd4.Sieve.Regular.excluded_le
#print axioms Odd4.Sieve.density_medium
#print axioms Odd4.Sieve.discrepancy_bound
#print axioms Odd4.Sieve.sieve_upper
#print axioms Odd4.Weak22.strongP
#print axioms Odd4.Weighted.above
#print axioms Odd4.Weighted.lowerBounds
#print axioms Odd4.Weighted.strongActual_iff
#print axioms Odd4.Weighted.valuation
#print axioms Odd4.Weighted.weakActual_iff
#print axioms Odd4.Weighted.weakLowerTwo
#print axioms Odd4.admissibleEndpoint
#print axioms Odd4.atom_bound
#print axioms Odd4.divisor_bound
#print axioms Odd4.divisor_bound_rpow
#print axioms Odd4.jacobi_all
#print axioms Odd4.linearizedTrim_iff_trimmedStrong
#print axioms Odd4.oddEndpoint_of_finite
#print axioms Odd4.sphere_lower
#print axioms Odd4.strong_above_two
#print axioms Odd4.strong_above_two_norm
#print axioms Odd4.trim_le_avgR_except
#print axioms Odd4.trimmed_strong
#print axioms Odd4.valuation_weights
#print axioms Odd4.weak22_both_of_strong
