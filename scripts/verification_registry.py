"""Commands, repository inputs and published proof outputs for independent checks."""

from dataclasses import dataclass


# Opaque generators can construct filenames dynamically within either of these trees.
RESEARCH = ('research', 'benchmarks')


@dataclass(frozen=True)
class Check:
    name: str
    command: tuple
    data: tuple = ()
    lean: bool = False
    outputs: tuple = ()


def experiment(name, *args, data=RESEARCH, lean=False, proof=None):
    outputs = tuple(f'{proof}-{label}-2048.lean' for label in ('fresh', 'crossed')) if proof else ()
    return Check(name, ('python3', '-m', f'experiments.{name}', *args), data, lean, outputs)


# Complex commands compute input filenames across modules. These groups include every
# fixture and reference result, also when one is added, renamed or removed.
CHECKS = (
    Check('unit-tests', ('python3', '-m', 'unittest', 'discover', '-s', 'tests'), lean=True),
    experiment('grouped_circle_count', '--check', data=('benchmarks/grouped-circle-count.json',)),
    experiment('two_chart_circle', '--check', data=('benchmarks/two-chart-circle.json',)),
    experiment('isolated_shell_readings', '--check', data=('benchmarks/isolated-shell-readings.json',)),
    experiment('two_norm_sum_readings', '--check', data=('benchmarks/two-norm-sum-readings.json',)),
    experiment('wedge_parity_support', '--check', data=('benchmarks/wedge-parity-support.json',)),
    experiment('adjacent_prefix_levels', '--check', data=('benchmarks/adjacent-prefix-levels.json',)),
    experiment('reciprocal_threshold_corrections', '--check', data=('benchmarks/reciprocal-threshold-corrections.json',)),
    experiment('ramified_sum_residue', '--check', data=('benchmarks/ramified-sum-residue.json',)),
    experiment('ninth_prefix_stopping', '--check', data=('benchmarks/ninth-prefix-stopping.json',)),
    experiment('three_dyadic_signed_byte', '--check', data=('benchmarks/three-dyadic-signed-byte.json',)),
    experiment('three_dyadic_prefix_menus', '--check', data=('benchmarks/three-dyadic-prefix-menus.json',)),
    experiment('ninth_prefix_query_counts', '--check', data=('benchmarks/ninth-prefix-query-counts.json',)),
    experiment('joint_dyadic_sum_menus', '--check', data=('benchmarks/joint-dyadic-sum-menus.json',)),
    experiment('delayed_grid_separation', '--check', data=('benchmarks/delayed-grid-separation.json',)),
    experiment('positive_grid_affine_rank', '--check', data=('benchmarks/positive-grid-affine-rank.json',)),
    experiment('all_width_native_endings', '--check', data=('benchmarks/all-width-native-endings.json',)),
    experiment('raw_prefix_sum_sampling', '--check', data=('benchmarks/raw-prefix-sum-sampling.json',)),
    experiment('box_smoothed_jacobi_prefix', '--check', data=('benchmarks/box-smoothed-jacobi-prefix.json',)),
    experiment('prime_grid_signature', '--check', data=('benchmarks/prime-grid-signature.json',)),
    experiment('even_moment_prime_slope', '--check', data=('benchmarks/even-moment-prime-slope.json',)),
    experiment('ordered_jacobi_moment_rows', '--check', data=('benchmarks/ordered-jacobi-moment-rows.json',)),
    experiment('smoothed_even_moment_intervals', '--check', data=('benchmarks/smoothed-even-moment-intervals.json',)),
    experiment('degree_seven_moment_replay', '--check', data=('benchmarks/degree-seven-moment-replay.json',)),
    experiment('even_moment_pair_bounds', '--check', data=('benchmarks/even-moment-pair-bounds.json',)),
    experiment('negative_eight_tame_pair', '--check', data=('benchmarks/negative-eight-tame-pair.json',)),
    experiment('half_indicator_sampling', '--check', data=('benchmarks/half-indicator-sampling.json',)),
    experiment('quadratic_lseries_precision', data=('benchmarks/quadratic-lseries-precision.json',)),
    experiment('half_indicator_kernel', data=('benchmarks/half-indicator-kernel.json',)),
    experiment('pell_unit_odd_part', data=('benchmarks/pell-unit-odd-part.json',)),
    experiment('smoothed_class_number_intervals',
               data=('benchmarks/smoothed-class-number-intervals.json',)),
    experiment('grouped_periodic_divisor_reading', '--check',
               data=('benchmarks/grouped-periodic-divisor-reading.json',)),
    experiment('grouped_reciprocal_prefix', '--check', data=('benchmarks/grouped-reciprocal-prefix.json',)),
    experiment('divisor_bin_bias', '--check', data=('benchmarks/divisor-bin-bias.json',)),
    experiment('modular_divisor_prefix', '--check', data=('benchmarks/modular-divisor-prefix.json',)),
    experiment('triple_divisor_bins', '--check', data=('benchmarks/triple-divisor-bins.json',)),
    experiment('periodic_wheel_controls', '--check', data=('benchmarks/periodic-wheel-controls.json',)),
    experiment('coupled_divisor_bins', '--check', data=('benchmarks/coupled-divisor-bins.json',)),
    experiment('divisor_grid_census', '--check', data=('benchmarks/divisor-grid-census.json',)),
    experiment('affine_product_census', '--check', data=('benchmarks/affine-product-census.json',)),
    experiment('divisor_alias_interval', '--check', data=('benchmarks/divisor-alias-interval.json',)),
    experiment('fixed_ratio_edge_census', '--check', data=()),
    Check('fixed_ratio_public_edge', ('python3', '-m', 'experiments.fixed_ratio_public_edge'),
          ('benchmarks/fixed-ratio-public-edge.json',), lean=True, outputs=('fixed-ratio-public-edge.lean',)),
    experiment('fractional_rough_lifts', data=('benchmarks/fractional-rough-lifts.json',)),
    experiment('fractional_matched_divisors', data=('benchmarks/fractional-matched-divisors.json',)),
    experiment('fractional_correction_menu', data=('benchmarks/fractional-correction-menu.json',)),
    experiment('fractional_prefix_wheel', data=('benchmarks/fractional-prefix-wheel.json',)),
    experiment('fractional_nonunit_prefix', data=('benchmarks/fractional-nonunit-prefix.json',)),
    experiment('changed_mask_frequency', data=('benchmarks/changed-mask-frequency.json',)),
    experiment('shared_square_mask_samples', data=('benchmarks/shared-square-mask-samples.json',)),
    experiment('square_mask_digit_queries', data=('benchmarks/square-mask-digit-queries.json',)),
    experiment('jacobi_square_masks', data=('benchmarks/jacobi-square-masks.json',)),
    experiment('stopping_rank_readout', data=('benchmarks/stopping-rank-readout.json',)),
    experiment('public_grid_targets', data=('benchmarks/public-grid-targets.json',)),
    experiment('rectangle_boundary_census', data=('benchmarks/rectangle-boundary-census.json',)),
    experiment('circle_mark_rational_grid', lean=True, data=('benchmarks/circle-mark-rational-grid.json',)),
    experiment('circle_mark_prefix_skip', lean=True, data=('benchmarks/circle-mark-prefix-skip.json',)),
    experiment('circle_mark_dyadic_lanes', lean=True, data=('benchmarks/circle-mark-dyadic-lanes.json',)),
    experiment('circle_mark_reduced', lean=True, data=('benchmarks/circle-mark-reduced.json',)),
    experiment('circle_mark_spacing', lean=True, data=('benchmarks/circle-mark-spacing.json',)),
    experiment('circle_projection_counts', lean=True, data=('benchmarks/circle-projection-counts.json',)),
    experiment('dyadic_center_compression', lean=True, data=('benchmarks/dyadic-center-compression.json',)),
    experiment('floor_shift_census', data=('benchmarks/floor-shift-census.json',)),
    experiment('cyclotomic_root_readings', lean=True, data=('benchmarks/cyclotomic-root-readings.json',)),
    Check('cyclotomic-root-readings-14',
          ('python3', '-m', 'experiments.cyclotomic_root_readings', '--gate-width-14'),
          ('benchmarks/cyclotomic-root-readings.json',)),
    experiment('inverse_cyclotomic_measurements', lean=True,
               data=('benchmarks/inverse-cyclotomic-measurements.json',)),
    Check('transposed-blocks', ('python3', '-m', 'experiments.transposed_block_receipt'),
          ('benchmarks/transposed-blocks.json',), True, ('transposed-blocks-2048.lean',)),
    Check('sparse-product-positions', ('python3', '-m', 'experiments.sparse_product_positions'),
          ('benchmarks/sparse-product-positions.json',), True,
          ('sparse-product-positions-2048.lean', 'sparse-product-separated-2048.lean')),
    Check('sparse-complement-positions', ('python3', '-m', 'experiments.sparse_complement_receipt'),
          ('benchmarks/sparse-complement-positions.json',), True,
          ('sparse-complement-low-198.lean', 'sparse-complement-low-2048.lean',
           'sparse-complement-mixed-2048.lean', 'sparse-complement-hidden-2048.lean',
           'sparse-complement-cyclic-carry-2048.lean')),
    experiment('cyclic_complement_census', data=()),
    experiment('normalized_gap_shape_census', data=()),
    Check('projected-collision-rows', ('python3', '-m', 'experiments.projected_collision_rows'),
          (), True, ('projected-row-sample-2048.lean',)),
    experiment('collision_sign_orbits', data=()),
    experiment('collision_vertex_orbits', data=()),
    experiment('sieve_slope_obstruction', data=()),
    experiment('sieve_direction_nonresidues', data=()),
    experiment('sieve_worst_error', data=()),
    experiment('signed_sparse_exponent_system', data=()),
    experiment('signed_mask_scope', data=()),
    experiment('signed_weighted_masks', data=()),
    experiment('gaussian_conductor_reading', data=()),
    experiment('euler_boundary_frequencies', data=()),
    experiment('opposite_euler_boundary', data=()),
    experiment('principal_midpoint_precision', data=()),
    experiment('signed_band_residue_sieve', data=()),
    experiment('signed_band_fermat', data=()),
    experiment('signed_band_companion', data=()),
    experiment('signed_band_singleton', data=()),
    experiment('signed_band_residue_mixing', data=()),
    experiment('signed_band_wheel_limit', data=()),
    experiment('signed_band_wheel_spacing', data=()),
    experiment('binary_split_gap', data=()),
    experiment('factor_sum_pascal_coefficient', data=()),
    experiment('pascal_residue_suffix', data=()),
    experiment('pascal_odd_prime_roots', data=()),
    experiment('pascal_odd_prime_menu', data=()),
    experiment('pascal_reading_curve', data=()),
    experiment('pascal_global_labels', data=()),
    experiment('pascal_five_choice_rate', data=()),
    experiment('pascal_survivor_choice', data=()),
    experiment('pascal_interval_histogram', data=('benchmarks/sparse-product-positions.json',)),
    experiment('pascal_width_cap', data=('benchmarks/sparse-product-positions.json',)),
    experiment('pascal_interval_stability', data=()),
    experiment('pascal_three_choice', data=()),
    experiment('fermat_frontier', data=('benchmarks/sparse-product-positions.json',)),
    experiment('fermat_root_update', data=('benchmarks/sparse-product-positions.json',)),
    experiment('signed_euler_samples', data=()),
    experiment('fermat_geometry', data=('benchmarks/sparse-product-positions.json',)),
    experiment('positive_five', data=()),
    experiment('positive_norm_rows', data=('benchmarks/reciprocal-anchors.json',)),
    experiment('fermat_allocation', data=('benchmarks/sparse-product-positions.json',)),
    experiment('smoothed_character_window', '--verify', lean=True, proof='smoothed-character',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('signed_euler_cost', data=()),
    experiment('smoothed_character_limits', '--verify', lean=True, proof='smoothed-limits',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('packed_fermat_streams', data=('benchmarks/reciprocal-anchors.json',)),
    experiment('short_jacobi_tables', data=()),
    experiment('prime_sign_lanes', '--verify', lean=True, proof='prime-sign-lanes',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')),
    Check('tilted_trace_band', ('python3', '-m', 'experiments.tilted_trace_band'),
          (), True, ('tilted-trace-168.lean',)),
    experiment('tilted_trace_batch', data=()),
    experiment('tilted_deterministic', data=()),
    experiment('tilted_direction', data=('PrimeFactors/TiltedDirection.lean',)),
    experiment('tilted_residues', data=()),
    experiment('tilted_trace_sieve_counts', data=()),
    experiment('tilted_trace_schedule', data=()),
    experiment('tilted_smoothing', data=()),
    experiment('tilted_prefix', data=('PrimeFactors/TiltedPrefix.lean',)),
    experiment('tilted_clipping', data=()),
    experiment('tilted_orbits', data=('benchmarks/tilted-orbits.json',)),
    experiment('tilted_unordered', data=()),
    experiment('tilted_shears', data=()),
    experiment('tilted_orientation', data=('PrimeFactors/TiltedOrientation.lean',)),
    experiment('tilted_hexagon_budget', data=('PrimeFactors/TiltedSliceMass.lean',)),
    experiment('tilted_primitive', data=('PrimeFactors/TiltedPrimitive.lean',)),
    experiment('tilted_pivot_budget', data=('PrimeFactors/TiltedPivotBudget.lean',)),
    experiment('tilted_swap', data=('PrimeFactors/TiltedSwap.lean',)),
    experiment('tilted_direct_shift', data=('benchmarks/tilted-direct.json',)),
    experiment('tilted_sign_cube', data=()),
    experiment('tilted_radix', data=('PrimeFactors/TiltedRadix.lean',)),
    experiment('tilted_phases', data=('PrimeFactors/TiltedPhases.lean',)),
    experiment('tilted_periods', data=()),
    experiment('tilted_outside', data=('PrimeFactors/TiltedOutside.lean',)),
    experiment('tilted_lifted', data=('PrimeFactors/TiltedLifted.lean', 'benchmarks/tilted-lifted.json')),
    experiment('tilted_extent', data=('PrimeFactors/TiltedExtentPrice.lean',)),
    experiment('tilted_moments', data=()),
    experiment('tilted_prefix_dp', data=('PrimeFactors/TiltedPrefixDP.lean',)),
    experiment('pascal_prefix_population', data=()),
    Check('pascal-opposite-endings', ('python3', '-m', 'experiments.pascal_opposite_endings', '--check'),
          ('research/certified-control.json',), True, ('pascal-opposite-endings-2048.lean',)),
    Check('pascal-native-divisibility', ('python3', '-m', 'experiments.pascal_native_divisibility', '--check'),
          ('research/certified-control.json',), True, ('pascal-native-divisibility-2048.lean',)),
    experiment('pascal_ratio_threshold', data=()),
    experiment('pascal_residue_mixed', data=('benchmarks/binary-split-deficit-family.json',)),
    Check('pascal-raw-collision', ('python3', '-m', 'experiments.pascal_raw_collision', '--verify'),
          (), True, ('pascal-raw-collision-first-124.lean', 'pascal-raw-collision-second-124.lean')),
    experiment('binary_split_multipliers', data=()),
    experiment('binary_split_scale_population', data=()),
    experiment('binary_split_all_scales', data=()),
    Check('binary-split-signed-subscales', ('python3', '-m', 'experiments.binary_split_signed_scales', '--check'),
          ('benchmarks/weighted-crowding.json', 'benchmarks/sparse-complement-positions.json'), True,
          ('binary-split-signed-subscale-2048.lean',)),
    Check('binary-split-rank-block', ('python3', '-m', 'experiments.binary_split_rank_block', '--check'),
          ('benchmarks/signed-trinomial-products.json', 'benchmarks/sparse-complement-positions.json'),
          True, ('binary-split-rank-crossed-2048.lean',)),
    Check('binary-split-deficit-family', ('python3', '-m', 'experiments.binary_split_deficit_family',
          '--reselect', '--check'), ('benchmarks/binary-split-deficit-family.json',),
          True, ('binary-split-deficit-family-2048.lean',)),
    experiment('binary_split_square', data=('benchmarks/signed-trinomial-products.json',
               'benchmarks/equal-six-budget.json'), lean=True),
    Check('signed-band-quadratic', ('python3', '-m', 'experiments.signed_band_quadratic'),
          ('benchmarks/signed-band-quadratic.json',), True, ('signed-band-quadratic-2048.lean',)),
    Check('crossed-signed-groups', ('python3', '-m', 'experiments.crossed_signed_groups'),
          ('benchmarks/crossed-signed-groups.json',), True,
          ('crossed-signed-exceptional-2048.lean', 'crossed-signed-colliding-2048.lean')),
    Check('signed-digit-residue-read', ('python3', '-m', 'experiments.signed_digit_residue_read'),
          ('benchmarks/signed-digit-residue-read.json',), True,
          ('signed-residue-grid-four-2048.lean', 'signed-residue-grid-sixteen-2048.lean')),
    Check('signed-carry-intervals', ('python3', '-m', 'experiments.signed_carry_intervals'),
          ('benchmarks/signed-carry-intervals.json',), True,
          ('signed-carry-interval-small.lean', 'signed-carry-interval-2048.lean')),
    Check('signed-trinomial-factors', ('python3', '-m', 'experiments.signed_trinomial_factors'),
          ('benchmarks/signed-trinomial-products.json',), True,
          ('signed-trinomial-first-2048.lean', 'signed-trinomial-second-2048.lean',
           'signed-trinomial-equal-difference.lean', 'signed-trinomial-equal-sum.lean')),
    Check('disjoint-signed-positions', ('python3', '-m', 'experiments.disjoint_signed_positions'),
          ('benchmarks/disjoint-signed-positions.json',), True,
          ('disjoint-signed-four-2048.lean', 'disjoint-signed-six-2048.lean')),
    Check('overlapping-signed-positions', ('python3', '-m', 'experiments.overlapping_signed_positions'),
          ('benchmarks/overlapping-signed-positions.json',), True,
          ('overlapping-signed-four-2048.lean', 'overlapping-signed-four-mixed-centers-2048.lean',
           'overlapping-signed-four-window.lean')),
    Check('forced-coset-witness', ('python3', '-m', 'experiments.forced_coset_witness'),
          ('benchmarks/cases.json',), True, ('forced-coset-one-2048.lean', 'forced-coset-two-2048.lean')),
    Check('collision-vertex-cohort', ('python3', '-m', 'experiments.collision_vertex_cohort'),
          (), True, ('vertex-cohort-255.lean',)),
    Check('collision-residue-tables', ('python3', '-m', 'experiments.collision_residue_tables'),
          (), True, ('residue-tables-255.lean',)),
    Check('collision-packed-tables', ('python3', '-m', 'experiments.collision_packed_tables'),
          (), True, ('packed-residue-tables-255.lean',)),
    experiment('certified_control', '--verify', lean=True, data=(
        'research/certified-control.json', 'benchmarks/controls/PocklingtonControl.lean',
        'benchmarks/quartic-factor-lanes.json')),
    experiment('many_character_receipt', '--verify', lean=True, data=(
        'research/many-character-windows.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('split_prime_receipt', lean=True, data=(
        'research/split-prime-panel.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('affine_prime_signs', lean=True, data=(
        'research/affine-prime-signs.json', 'research/split-prime-holdout.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('projected_wheel_receipt', '--check', data=(
        'research/many-character-windows.json', 'benchmarks/controls/ProjectedWheelPrivate.lean')),
    Check('projected-wheel-lean', ('lake', 'env', 'lean', 'benchmarks/controls/ProjectedWheelPrivate.lean'),
          ('benchmarks/controls/ProjectedWheelPrivate.lean',), True),
    experiment('three_target_limits', lean=True, data=(
        'research/three-target-limits.json', 'research/certified-control.json')),
    experiment('negative_menu_control', '--check', data=('research/negative-menu-control.json',), lean=True),
    experiment('divisor_weight_sectors', '--check', lean=True, data=(
        'benchmarks/sifted-divisor-window.json', 'research/divisor-weight-sectors.json')),
    experiment('rectangular_winner_receipt', lean=True, proof='rectangular-exact', data=(
        'research/certified-control.json', 'benchmarks/unit-quartic.json',
        'research/rectangular-multiplier-products.json', 'research/rectangular-winning-rows.json')),
    experiment('trace_population_receipt', lean=True, proof='trace-population', data=(
        'research/certified-control.json', 'benchmarks/unit-quartic.json')),
    experiment('intermediate_menu_receipt', '--check', data=('benchmarks/intermediate-totient-rows.json',), lean=True,
               proof='intermediate-menu-exclusion'),
    experiment('intermediate_private_shift_receipt', '--check', lean=True, proof='intermediate-private-shift',
               data=('research/certified-control.json', 'benchmarks/unit-quartic.json')),
    experiment('full_width_totient_divisor', '--check', lean=True, data=(
            'benchmarks/grouped-norm.json', 'benchmarks/reduced-orders.json',
            'research/certified-control.json', 'research/three-target-limits.json')),
    experiment('fixed_window_digit_packing', '--check', data=(
        'research/fixed-window-digit-packing.json', 'benchmarks/intermediate-totient-rows.json',
        'benchmarks/fixed-window-digit-packing.json')),
    experiment('high_word_sum_ranking', '--check', data=('research/high-word-sum-ranking.json',)),
    experiment('high_word_suffix_ranking', '--check', data=('research/high-word-suffix-ranking.json',)),
    experiment('fractional_word_ranking', '--check', data=('research/fractional-word-ranking.json',)),
    experiment('word_ranking_tail', data=('benchmarks/high-word-suffix-ranking.json',)),
    experiment('rotated_coefficient_filter', data=('benchmarks/rotated-coefficient-filter.json',)),
    experiment('signed_index_notches', data=('benchmarks/signed-index-notches.json',)),
    experiment('jacobi_moment_periods', data=('benchmarks/jacobi-moment-periods.json',)),
    experiment('jacobi_stride_period_tests', data=('benchmarks/jacobi-stride-period-tests.json',)),
    experiment('jacobi_period_scale_compare', data=('benchmarks/jacobi-period-scales.json',
                                                   'benchmarks/predecessor-square.json')),
    experiment('jacobi_scalar_stride', data=('benchmarks/jacobi-scalar-stride.json',)),
    experiment('jacobi_square_period_family', data=('benchmarks/jacobi-square-period-family.json',)),
    experiment('jacobi_middle_degree', data=('benchmarks/jacobi-middle-degree.json',)),
    experiment('jacobi_weighted_middle', data=('benchmarks/jacobi-weighted-middle.json',)),
    experiment('jacobi_moment_zeros', '--check', data=('benchmarks/jacobi-moment-zeros.json',)),
    experiment('jacobi_period_weight', data=('benchmarks/jacobi-period-weight.json',)),
    experiment('jacobi_scale_prime_remainder', '--check', data=('benchmarks/jacobi-scale-prime-remainder.json',)),
    experiment('opposite_square_scales', data=('benchmarks/opposite-square-scales.json',)),
    experiment('four_neighbor_scales', data=('benchmarks/four-neighbor-scales.json',)),
    experiment('square_divisor_clue_window', data=('benchmarks/square-divisor-clue-window.json',)),
    experiment('opposite_scale_valuations', '--check', lean=True, proof='opposite-scale-valuations',
               data=('benchmarks/opposite-scale-valuations.json', 'benchmarks/unit-quartic.json',
                     'research/certified-control.json')),
    experiment('jacobi_square_scale_sieve', data=('benchmarks/jacobi-square-scale-sieve.json',)),
    experiment('jacobi_scale_gcd_screen', data=('benchmarks/jacobi-scale-gcd-screen.json',)),
    experiment('jacobi_scale_valuations', '--check', lean=True, proof='jacobi-scale-valuations',
               data=('benchmarks/jacobi-scale-valuations.json', 'benchmarks/unit-quartic.json',
                     'research/certified-control.json')),
    experiment('neighboring_jacobi_samples', '--exhaustive', data=('benchmarks/neighboring-jacobi-samples.json',)),
    experiment('quotient_strip_farey', data=('benchmarks/quotient-strip-farey.json',
                                            'benchmarks/quotient-strip-levels.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_stationary', data=('benchmarks/quotient-strip-stationary.json',
                                                 'benchmarks/endpoint-offset-product.json',
                                                 'research/certified-control.json', 'benchmarks/gap-stride.json')),
    experiment('quotient_strip_prime_sieve', data=('benchmarks/quotient-strip-prime-sieve.json',
                                                 'benchmarks/quotient-strip-farey.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_integer_radius', data=('benchmarks/quotient-strip-integer-radius.json', 'benchmarks/quotient-strip-lehman-support.json')),
    experiment('quotient_strip_all_hits', '--extended', data=('benchmarks/quotient-strip-all-hits.json', 'benchmarks/quotient-strip-lehman-support.json')),
    experiment('quotient_strip_ratio_blocker', data=('benchmarks/quotient-strip-ratio-blocker.json', 'benchmarks/quotient-strip-lehman-support.json')),
    experiment('quotient_strip_ratio_advice', data=('benchmarks/quotient-strip-ratio-advice.json',)),
    experiment('quotient_strip_neighbor_certificate', data=('benchmarks/quotient-strip-neighbor-certificate.json',)),
    experiment('quotient_strip_lift_occupancy', data=('benchmarks/quotient-strip-lift-occupancy.json',)),
    experiment('quotient_strip_integer_extrema', data=('benchmarks/quotient-strip-integer-extrema.json',)),
    experiment('quotient_strip_residue_rectangles', data=('benchmarks/quotient-strip-residue-rectangles.json',)),
    experiment('quotient_strip_weight_records', data=('benchmarks/quotient-strip-weight-records.json',)),
    experiment('quotient_strip_discriminant_reuse', data=('benchmarks/quotient-strip-cover-cost.json',
                                                         'benchmarks/quotient-strip-discriminant-reuse.json')),
    experiment('quotient_strip_prime_wheel', data=('benchmarks/quotient-strip-cover-cost.json',
                                                  'benchmarks/quotient-strip-prime-wheel.json')),
    experiment('quotient_strip_early_coverage', data=('benchmarks/quotient-strip-early-coverage.json',)),
    experiment('quotient_strip_cover_cost', data=('benchmarks/quotient-strip-cover-cost.json',
                                                 'benchmarks/quotient-strip-neighbor-certificate.json')),
    experiment('quotient_strip_full_width_boxes', data=('benchmarks/quotient-strip-full-width-boxes.json',
                                                       'benchmarks/cases.json')),
    experiment('quotient_strip_convergents', data=('benchmarks/quotient-strip-convergents.json', 'benchmarks/quotient-strip-lehman-support.json')),
    experiment('quotient_strip_gap_roots', data=('benchmarks/quotient-strip-gap-roots.json', 'benchmarks/quotient-strip-lehman-support.json')),
    experiment('quotient_strip_allocation', data=('benchmarks/quotient-strip-allocation.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_closest', data=('benchmarks/quotient-strip-closest.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_lehman_support', data=('benchmarks/quotient-strip-lehman-support.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_global_squares', data=('benchmarks/quotient-strip-global-squares.json',
                                                     'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_width_holdout', data=('benchmarks/quotient-strip-width-holdout.json',)),
    experiment('quotient_strip_coordinate', data=('benchmarks/quotient-strip-coordinate.json',
                                                'benchmarks/quotient-strip-farey.json', 'benchmarks/modular-hyperbola.json')),
    experiment('quotient_strip_levels', data=('benchmarks/quotient-strip-levels.json',
                                              'benchmarks/modular-hyperbola.json',
                                              'benchmarks/endpoint-offset-product.json',
                                              'research/certified-control.json')),
    experiment('quotient_strip_localization', data=('benchmarks/quotient-strip-localization.json',)),
    experiment('jacobi_four_width', data=('benchmarks/jacobi-four-width.json',)),
)


# These two files supply the actual fresh and crossed prime witnesses to published_controls().
_PUBLISHED_CONTROL_DIGESTS = {
    'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925',
    'benchmarks/unit-quartic.json': '407253ee9b4eb36df4cd324821d2bcc727e0e90e7ebb54a8301d9aca259be1fc',
}
_CONTROL_IMPORTS = ('PrimeFactors/Certificate.lean', 'PrimeFactors/FixedBaseSignature.lean',
                    'PrimeFactors/PartialOrder.lean')


# Each reviewed command kernel-checks its generated sources. The first two also
# compare them with source hashes in the receipt. Pin the raw inputs and the transitive Python
# driver digest measured by verify_checks. Take the union of project imports
# from those same verified sources before recording or updating these roots.
# Keep the reviewed Check independent of the live CHECKS entry so a changed
# command, input specification or output contract needs a new review.
REVIEWED_GENERATORS = {
    # These four finite searches use the same cohort certificate generator.
    # Their inputs are generated deterministically by the reviewed drivers.
    Check('tilted_trace_band', ('python3', '-m', 'experiments.tilted_trace_band'),
          (), True, ('tilted-trace-168.lean',)): {
        'driver_sha256': 'adb9bc282dfae49d638f6ab3543044bef7fd61b46e775f319cf20d09b3637381',
        'fixtures': {},
        'output_sha256': {
            'tilted-trace-168.lean': '4f40ac6d110fba0c8282baede024930ec082fa7f674d65e52ae0ae8f72a5a9cb',
        },
        'roots': ('PrimeFactors/Certificate.lean',),
    },
    Check('collision-vertex-cohort', ('python3', '-m', 'experiments.collision_vertex_cohort'),
          (), True, ('vertex-cohort-255.lean',)): {
        'driver_sha256': 'ccb47fd4b97e301b5a64e86063fd9bea20a24f8c9dcf060d43e2b7e3c5082daf',
        'fixtures': {},
        'output_sha256': {
            'vertex-cohort-255.lean': '6d333c859fd1220d4a00ba28800c792ec84bc14293ccf809213f627bfa01a396',
        },
        'roots': ('PrimeFactors/Certificate.lean',),
    },
    Check('collision-residue-tables', ('python3', '-m', 'experiments.collision_residue_tables'),
          (), True, ('residue-tables-255.lean',)): {
        'driver_sha256': '61c545a0dcb43bdd0df05eb643742e4246b2c19773f52fdfec8b2ca11cdc5590',
        'fixtures': {},
        'output_sha256': {
            'residue-tables-255.lean': '6d333c859fd1220d4a00ba28800c792ec84bc14293ccf809213f627bfa01a396',
        },
        'roots': ('PrimeFactors/Certificate.lean',),
    },
    Check('collision-packed-tables', ('python3', '-m', 'experiments.collision_packed_tables'),
          (), True, ('packed-residue-tables-255.lean',)): {
        'driver_sha256': '2090196caab78d33e1498326436f7e2564e7f0301965ccd371794eef155e7bad',
        'fixtures': {},
        'output_sha256': {
            'packed-residue-tables-255.lean': '6d333c859fd1220d4a00ba28800c792ec84bc14293ccf809213f627bfa01a396',
        },
        'roots': ('PrimeFactors/Certificate.lean',),
    },
    experiment('prime_sign_lanes', '--verify', lean=True, proof='prime-sign-lanes',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': '87dd165de683faa50b017afe0dc8803bc4066facffbda11783b2a05ac8c5cf9f',
        'fixtures': {
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
            'benchmarks/smoothed-character-witnesses.json': 'c7396d1e2ca346653b91d78397d04685a4150478efdeebd5e3eff99fb4b7f083',
        },
        'output_sha256': {
            'prime-sign-lanes-fresh-2048.lean': 'd5be09f675fbb31bf893bb077e19ae1e05673004dce26572a8e1c95162f6ba59',
            'prime-sign-lanes-crossed-2048.lean': '037c3cc694459c8a33776d713e2484cec33042d513ae8368f8b3c923be3a2d98',
        },
        'roots': ('PrimeFactors/PrimeSignLanes.lean',),
    },
    experiment('smoothed_character_limits', '--verify', lean=True, proof='smoothed-limits',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': '0287c67b398c77b8d9cdc63aec1566114e32f59a0e65b2047bb285276a10079f',
        'fixtures': {
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
            'benchmarks/smoothed-character-witnesses.json': 'c7396d1e2ca346653b91d78397d04685a4150478efdeebd5e3eff99fb4b7f083',
        },
        'output_sha256': {
            'smoothed-limits-fresh-2048.lean': 'e5c454d21d4be6b2176e0c156e2c47a31296d5b78863932794f238ca730366db',
            'smoothed-limits-crossed-2048.lean': '894a144f97bf833ffa2f5f19d48da84fc2877662966486f1e038c415001fb079',
        },
        'roots': ('PrimeFactors/SmoothedCompositeSurvivors.lean', 'PrimeFactors/SmoothedRowFloor.lean'),
    },
    # Each public bound has one fixed Lean import. Replay both when the witnesses,
    # the generator, or any of that import's dependencies change.
    experiment('smoothed_character_window', '--verify', lean=True, proof='smoothed-character',
               data=('benchmarks/smoothed-character-witnesses.json', 'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': '2ff1b8f2483b0e52da30249df910837958b3ec04cb0d4500f1e5749048565d43',
        'fixtures': {
            'benchmarks/smoothed-character-witnesses.json': 'c7396d1e2ca346653b91d78397d04685a4150478efdeebd5e3eff99fb4b7f083',
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
        },
        'output_sha256': {
            'smoothed-character-fresh-2048.lean': '72723543524dcaa7ce4664abf3fdecfc3e9b7d4781dc75ce0ec37c4df4a66660',
            'smoothed-character-crossed-2048.lean': '72116da5df740bcdeec68469b667e597646bfabf84f1509f4ba233e514a5bb9e',
        },
        'roots': ('PrimeFactors/SmoothedCharacterWindow.lean',),
    },
    # Each entrypoint kernel-checks a temporary proof, then atomically publishes those bytes.
    Check('pascal-native-divisibility', ('python3', '-m', 'experiments.pascal_native_divisibility', '--check'),
          ('research/certified-control.json',), True, ('pascal-native-divisibility-2048.lean',)): {
        'driver_sha256': '8674172d598ae11d54f6f8fda9168655f6fbe4b2d404e4d3c0a97d6408d09626',
        'fixtures': {'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925'},
        'output_sha256': {'pascal-native-divisibility-2048.lean': 'c0706491ec1a53783b72e80d97bc208f1ceed9d16a5e88a08b0f4eee36e27e49'},
        'roots': ('PrimeFactors/PascalNativeDivisibility.lean',),
    },
    Check('pascal-opposite-endings', ('python3', '-m', 'experiments.pascal_opposite_endings', '--check'),
          ('research/certified-control.json',), True, ('pascal-opposite-endings-2048.lean',)): {
        'driver_sha256': '4c7f09a374941e543674be9dcc6f89797734cad71c5933eb3e82c9bdb7cd7a67',
        'fixtures': {'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925'},
        'output_sha256': {'pascal-opposite-endings-2048.lean': 'b820f0eca4bd352693ace1fbc98c8ba1b55da8757bafa02ca261fe840ef1a719'},
        'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/FactorSumPascalCoefficient.lean',
                  'PrimeFactors/FixedBaseSignature.lean', 'PrimeFactors/PartialOrder.lean'),
    },
    # These four drivers have fixed data and kernel targets. Empty output pins
    # mean the check publishes no Pages proof and changed inputs run uncached.
    Check('transposed-blocks', ('python3', '-m', 'experiments.transposed_block_receipt'),
          ('benchmarks/transposed-blocks.json',), True, ('transposed-blocks-2048.lean',)): {
        'driver_sha256': 'b9130017698e80a16ad6e1df155f20af9b11368175a06c76b5944d13d215d55f',
        'fixtures': {
            'benchmarks/transposed-blocks.json': '14f64ba2d4927f4f414f822fdf2fe4113b120264e5c65e0eb28a79833a518c4b',
        },
        'output_sha256': {
            'transposed-blocks-2048.lean': '87c325004bfe22f44653adf695fd289135e79f9aa6f2377233e29f2564fe30ff',
        },
        'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/PartialOrder.lean'),
    },
    experiment('certified_control', '--verify', lean=True, data=(
            'research/certified-control.json', 'benchmarks/controls/PocklingtonControl.lean',
            'benchmarks/quartic-factor-lanes.json')): {
        'driver_sha256': 'f4149f93b80acfd85d893e2f03c63ef2fb62611ef23b191e709c3b27a1cd1878',
        'fixtures': {
            'benchmarks/controls/PocklingtonControl.lean': '151ac0b45d320bb8c34c634c428ab22e6c02e99c06cb3fa30dfc9364c99ada0b',
            'benchmarks/quartic-factor-lanes.json': 'c8af06f80961cb27a8dbc002e5631425ef22bf048d54ab2310c12ee04b74a911',
            'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925',
        },
        'output_sha256': {},
        'roots': ('benchmarks/controls/PocklingtonControl.lean',),
    },
    experiment('affine_prime_signs', lean=True, data=(
            'research/affine-prime-signs.json', 'research/split-prime-holdout.json',
            'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': '260b0e49bc16f8906be10e860d30dfc781c3e3b442f82457c63dd485a222ee77',
        'fixtures': {
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
            'research/affine-prime-signs.json': 'c17c5d7444ab814d8d5a6444ad5f02cb0c187bbb3c4dca1a45bf39f50ce9fc6f',
            'research/split-prime-holdout.json': 'e795e42460e244e769b2204024d25f169550c2b513e2b42f900dafbf831596c9',
        },
        'output_sha256': {},
        'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/Pratt.lean'),
    },
    experiment('divisor_weight_sectors', '--check', lean=True, data=(
            'benchmarks/sifted-divisor-window.json', 'research/divisor-weight-sectors.json')): {
        'driver_sha256': '4487f4e20ed893204693bf7cb6f35a8dc91fc556060eaec53a23a49699abb71d',
        'fixtures': {
            'benchmarks/sifted-divisor-window.json': 'b444533f30a95f5d9bc0d371500db586683cbda9d17334a86ff803c7b60a345d',
            'research/divisor-weight-sectors.json': '8325fad9fc6e44d626a793854923e03031069d1d2f2abdd8d94cde3e97f2755c',
        },
        'output_sha256': {},
        'roots': ('PrimeFactors/SiftedDivisorWindow.lean', 'PrimeFactors/WeightDivisorSector.lean'),
    },
    # This command checks a disposable build/ proof, with no Pages artifact.
    experiment('full_width_totient_divisor', '--check', lean=True, data=(
            'benchmarks/grouped-norm.json', 'benchmarks/reduced-orders.json',
            'research/certified-control.json', 'research/three-target-limits.json')): {
        'driver_sha256': 'b30ff3d3f30493dff041413c6f401a2edfa9d1d116d994131817c7aaffd02790',
        'fixtures': {
            'benchmarks/grouped-norm.json': '542a1231157c0b9a58e15e96d0ee6387c7fe2269928c4d7de05055af746b7d79',
            'benchmarks/reduced-orders.json': 'e9dca8eeb509662a5fd26887aaf5a9ac1ea99d629141de2f5e3fa654291e986b',
            'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925',
            'research/three-target-limits.json': 'f6e75fd1e0d63bbca77e5173071e0ef867de517f2485cdbad36c54c4d2ccdf37',
        },
        'output_sha256': {},
        'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/CyclotomicDigitPeriod.lean',
                  'PrimeFactors/CyclotomicRadixLift.lean', 'PrimeFactors/FixedBaseSignature.lean',
                  'PrimeFactors/PartialOrder.lean', 'PrimeFactors/UniversalSumStride.lean'),
    },
    experiment('negative_menu_control', '--check', data=('research/negative-menu-control.json',), lean=True): {
        'driver_sha256': '4d1e329b011c9445dcbda69a1579921ce1abb5f4ffa2e6d01b81fd833a2fbd3b',
        'fixtures': {
            'research/negative-menu-control.json': '3d59264245494edc74b188c5bf451df87307db8c04f849bea96ba06248f33e41',
        },
        'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/PartialOrder.lean',
                  'PrimeFactors/NegativeTargetObstruction.lean'),
    },
    experiment('three_target_limits', lean=True, data=(
            'research/three-target-limits.json', 'research/certified-control.json')): {
        'driver_sha256': '4a1cb1bab3e907a145f9cfb99f0471806afb646a8a34aa1cc6c77e86fb36e398',
        'fixtures': {
            'research/three-target-limits.json': 'f6e75fd1e0d63bbca77e5173071e0ef867de517f2485cdbad36c54c4d2ccdf37',
            'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925',
        },
        'roots': ('PrimeFactors/ThreeRootTargets.lean', 'PrimeFactors/Certificate.lean',
                  'PrimeFactors/FixedBaseSignature.lean', 'PrimeFactors/PartialOrder.lean'),
    },
    # The reviewed entrypoints emit exactly two public proofs. Both hashes were
    # matched to an independent checkout's successful kernel receipts. Pin every
    # observed fixture, including the retrospective rectangular comparison, and
    # all imports appearing in either output. A change runs the command uncached.
    **{
        experiment(name, *args, data=tuple(fixtures), lean=True, proof=prefix): {
            'driver_sha256': driver,
            'fixtures': fixtures,
            'output_sha256': {f'{prefix}-fresh-2048.lean': fresh, f'{prefix}-crossed-2048.lean': crossed},
            'roots': roots,
        }
        for name, args, prefix, fixtures, driver, fresh, crossed, roots in (
            ('rectangular_winner_receipt', (), 'rectangular-exact', {
                **_PUBLISHED_CONTROL_DIGESTS,
                'research/rectangular-multiplier-products.json': '5dd4345b37cd1ddc6f0880f95dcec673f3a54c94cdbdc1535a70f9e623e58d3a',
                'research/rectangular-winning-rows.json': 'bbd2c57b3fec854ce498dea356b0f3e9c550fa468ea67af474056fa22c7a6aec',
             },
             '443d03c4287e8a27a38e0af8e38f864393ecf40760c51ea66d723195e009c170',
             '13ef62c62359e5d0f9c37154e553c726350e2409684d05ea74a723f2e2662c32',
             'f469c85ff895d7afa52a43859c3fc8db2bc2eea7f90f69298211ebf1f2852447',
             (*_CONTROL_IMPORTS, 'PrimeFactors/RectangularRowNormalization.lean',
              'PrimeFactors/RectangularDistinctProducts.lean')),
            ('trace_population_receipt', (), 'trace-population', _PUBLISHED_CONTROL_DIGESTS,
             '5c9d0e37326fb75d3446552fb7a5114ef144a4958016b6cb363715440a656325',
             '2000b143bece9233eff4675aa0aaa0520bbae27346109acd5adb333148833bac',
             'bdb5efabf89d675a0a10feb5fba8853cfee324008452587865c0c878215c155d',
             (*_CONTROL_IMPORTS, 'PrimeFactors/TraceOrderPopulation.lean', 'PrimeFactors/PowerImageDenominator.lean')),
            ('intermediate_menu_receipt', ('--check',), 'intermediate-menu-exclusion', {
                'benchmarks/intermediate-totient-rows.json': 'f8fd1324cbb29e3972e7574e5d8ba037be9a7d587c9658003639937521ee627f',
             },
             '9387c97e318be6392c1d2cd0843b699bebd2c8d25799167c9946144d2bc7c928',
             'faaaf126df7c74ae56e0afc755ed9765ee5f7542d13be2475c7616d9e98adf5a',
             '090431abfddd9e5cd2311706ca95f0e4e5e9f531808206a01c93738ec8a4837a',
             ('PrimeFactors/IntermediateMenuCertificate.lean',)),
            ('intermediate_private_shift_receipt', ('--check',), 'intermediate-private-shift',
             _PUBLISHED_CONTROL_DIGESTS,
             '75bc7caf493917c6b6c315da22dcfe25303da6f67de5bb7a3406b1627ce73c0d',
             'cbe73f353737bf9b0dd2f9b986b128e9be3e55e6f373950083b4f963a5194857',
             '885ce9c2ad0aa0f518f6bdfbca2476f4bb3260382665a9cd60e2bf309977c4b8',
             (*_CONTROL_IMPORTS, 'PrimeFactors/IntermediatePrivateShiftWindow.lean')),
        )
    },
    # Both commands publish their fresh and crossed kernel-checked proofs.
    # Exact output bytes are required before a narrow record may be saved or restored.
    **{
        experiment(name, '--check', lean=True, proof=prefix, data=(
                fixture, 'benchmarks/unit-quartic.json', 'research/certified-control.json')): {
            'driver_sha256': driver,
            'fixtures': {
                fixture: fixture_hash,
                'benchmarks/unit-quartic.json': '407253ee9b4eb36df4cd324821d2bcc727e0e90e7ebb54a8301d9aca259be1fc',
                'research/certified-control.json': '177384087f418b4018993343e24397cce9307d2db81d3fa51b8d138f4519c925',
            },
            'output_sha256': {f'{prefix}-fresh-2048.lean': fresh, f'{prefix}-crossed-2048.lean': crossed},
            'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/FixedBaseSignature.lean',
                      'PrimeFactors/JacobiScaleValuations.lean', 'PrimeFactors/PartialOrder.lean', *extra_roots),
        }
        for name, prefix, fixture, driver, fixture_hash, fresh, crossed, extra_roots in (
            ('opposite_scale_valuations', 'opposite-scale-valuations', 'benchmarks/opposite-scale-valuations.json',
             '5e4abe42be182c1ef8db6b1bae93c9d5a0e91f88e0a32fbd6e8961e576b0ff73',
             'a666e213792300be89e7df756daff84a8043c6a17a44b41d1672e7990f24e06d',
             '948fdec98dcdd88a2b595a4b839117debdd269cefc3de48185919fd5b7161af3',
             '8b0353eec799851f1c9e95cb4f997c7767ddb7d720c18e303f995b35199a9c56',
             ('PrimeFactors/SuccessorSquareScale.lean',)),
            ('jacobi_scale_valuations', 'jacobi-scale-valuations', 'benchmarks/jacobi-scale-valuations.json',
             '94715beaa035c255731566f0ab95507a0be8158f8f29ad8e7b78cc6b3ecb75e0',
             'fc1fee83147951da2f086b7232974636ce63720acd6ce74df9f419af9c09ead1',
             'cdbd6099f7614105d91719310ff4a94ff1bf9ce562292f871d8ca4d2887db224',
             '321ba3a619de6ac663c3c35c893ca95df18280f228c688c354e16d5f211b6ca9', ()),
        )
    },
    # Each command checks two generated proofs with the same fixed import.
    # The source-list digest covers their individual SHA-256 hashes in check order.
    experiment('many_character_receipt', '--verify', lean=True, data=(
            'research/many-character-windows.json', 'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': '9bda35e3ba4be3c1dec5d7730d51d8aa3a9236e206df00f6c496714cf6dafdd5',
        'fixtures': {
            'research/many-character-windows.json': 'db66aae0d5722e813526cf3b98051cd3dccb70e9af1b8817dc019f403c1f80b5',
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
        },
        'source_list_sha256': 'a046c30a581a22aac0360f6e9fd5fad7d6e907385cbf9e68c483a50b8e121743',
        'roots': ('PrimeFactors/CharacterWindowRate.lean',),
    },
    experiment('split_prime_receipt', lean=True, data=(
            'research/split-prime-panel.json', 'benchmarks/reciprocal-anchors.json')): {
        'driver_sha256': 'a79af37869a74058432f6eb66dfb0dbcf6e7f7dbd8aed19a92613876496fa26b',
        'fixtures': {
            'research/split-prime-panel.json': 'd7f655e485a83e74ff2663656142d48bdb7efcd5b48271b658a8dd86fc9ad810',
            'benchmarks/reciprocal-anchors.json': '221ccdc41e625582bce02b184b63a94cdd9f975a4f11b86aa9ad0761f3a9c1ee',
        },
        'source_list_sha256': 'f6ccfebc9a3d885648da8c1cff467d1cc7b59b906df73d6659cb5a62d56427ac',
        'roots': ('PrimeFactors/SplitPrimeBudget.lean',),
    },
    # The seven commands compare their computed rows with the fixture before
    # checking explicit factorizations rendered by scripts.factor. A complete
    # review replay recorded the ordered list of SHA-256 hashes of the exact
    # sources passed to Lean. Hash its canonical JSON, retaining duplicates.
    **{
        experiment(name, data=(fixture,), lean=True): {
            'driver_sha256': driver,
            'fixtures': {fixture: fixture_hash},
            'source_list_sha256': source_list_hash,
            'roots': ('PrimeFactors/Certificate.lean', 'PrimeFactors/Pratt.lean'),
        }
        for name, fixture, driver, fixture_hash, source_list_hash in (
            ('circle_mark_rational_grid', 'benchmarks/circle-mark-rational-grid.json',
             '29595c8d7ef7878b133455c0b9e46d2098a523ee579fdd4c1ad911afcabbcadd',
             'd9f1feaedba76bfdc7a65fe3303ff4efe3414ee441710aed34f8775862cbfe38',
             'e458916395d60c9ff9ca0729e37f1ffd29ac11fc6b7bccf6bdd543419d8d1cde'),
            ('circle_mark_prefix_skip', 'benchmarks/circle-mark-prefix-skip.json',
             'a073d9ef8e5ce7c05bb8efcd731b858497f6edf8f5dd06f6f60b6a6e9830a161',
             '60a358c4bc3159c10b0e3f75babafbcba1b348c88f1d6603ac59b96314121008',
             '6e240b4c1adfd0032dd8e63b72ee3a0151db1a1ebf3f6329145b3b1221c58478'),
            ('circle_mark_dyadic_lanes', 'benchmarks/circle-mark-dyadic-lanes.json',
             'ea7f5a66877efab5420f96292b2d3a00f53d65755921f5578933c695a30d0bcc',
             '4ac95f2b9736765499eb12162a138726788f215a45cce19b38e22feffeab7062',
             'fa88b71f18d7da88be7fc68967ef0a844ec6fb1ddb667e8e0134d7752e03473d'),
            ('circle_mark_reduced', 'benchmarks/circle-mark-reduced.json',
             '4317f839659f77e8058640ab3f96401a0b99d60e58659a3d5c3994f80e604274',
             'f09a7a6c20fcd112a6c88ef78bbed0b3cc3dc223d60e110f3fcd49f96faba418',
             '2b4b6f28e1bd0bfd868dbcfe4d757e5984d7a15f02d8e5dae794b73d11cd9a08'),
            ('circle_mark_spacing', 'benchmarks/circle-mark-spacing.json',
             'f6fdd9deb7b0deac30342f7b60a67ce8d7b8ae5d9921eb76f89b17efe9b3874f',
             '97cb86cd97f0bd7f54341a8268027baa37599402ae80d847e7f2c56f867bf52e',
             'd2b421ac501b0c0768293fa432b64e7d7c7392290fd778fd395b5fb614cbfebb'),
            ('circle_projection_counts', 'benchmarks/circle-projection-counts.json',
             'b2442d82103aeaffdfcfee16e5d4273306e03a4dd0528c36c7c54ab0be3f704d',
             'a886af93bb56a109bb19129f0e39b632c8f26468704efd983dfa7038bf37bdb4',
             '500a01b4b9493d7a0d20e2962420544504c256301120fe1ec79cbcb8a6bd5e42'),
            ('dyadic_center_compression', 'benchmarks/dyadic-center-compression.json',
             'd836ad8fc2c176b6604159bf8fc936db269ee5931f8154bd1acc83ee0833cb0e',
             '1a8ad65a46577dd1a5c351f2fa883e5126dde713d4deaa390b18199e5c2e9f7f',
             '3ac9ef6bcf712e00ef009a17ed707b7e9a4a90d3eca91c8ce72f6c510c8126a8'),
        )
    },
}


# Exact byte identities for the invocation guard, its predecessor with published
# output pins, and the earlier unpinned planner. Unrecognized revisions recheck.
COMPATIBLE_PLANNER = (
    "d9208379b53d32a907209d6ce240847facb8db69845331d7c1d8e8490909a2a4",
    "a2740744555f7fa5950c7bf7a1daa259a16783b671471ddbf7747aee2e4181e9",
    "f8de19a93369b7308490dd7230042b3c272a54fcd1a8952415a4cd17364c6199",
)
