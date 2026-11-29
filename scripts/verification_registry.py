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
    experiment('certified_control', '--verify', lean=True, data=(
        'research/certified-control.json', 'benchmarks/controls/PocklingtonControl.lean',
        'benchmarks/quartic-factor-lanes.json')),
    experiment('many_character_receipt', '--verify', lean=True, data=(
        'research/many-character-windows.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('split_prime_receipt', lean=True, data=(
        'research/split-prime-panel.json', 'benchmarks/reciprocal-anchors.json')),
    experiment('affine_prime_signs', data=RESEARCH, lean=True),
    experiment('projected_wheel_receipt', '--check', data=(
        'research/many-character-windows.json', 'benchmarks/controls/ProjectedWheelPrivate.lean')),
    Check('projected-wheel-lean', ('lake', 'env', 'lean', 'benchmarks/controls/ProjectedWheelPrivate.lean'),
          ('benchmarks/controls/ProjectedWheelPrivate.lean',), True),
    experiment('three_target_limits', lean=True, data=(
        'research/three-target-limits.json', 'research/certified-control.json')),
    experiment('negative_menu_control', '--check', data=('research/negative-menu-control.json',), lean=True),
    experiment('divisor_weight_sectors', '--check', data=RESEARCH, lean=True),
    experiment('rectangular_winner_receipt', data=RESEARCH, lean=True, proof='rectangular-exact'),
    experiment('trace_population_receipt', data=RESEARCH, lean=True, proof='trace-population'),
    experiment('intermediate_menu_receipt', '--check', data=('benchmarks/intermediate-totient-rows.json',), lean=True,
               proof='intermediate-menu-exclusion'),
    experiment('intermediate_private_shift_receipt', '--check', data=RESEARCH, lean=True,
               proof='intermediate-private-shift'),
    experiment('full_width_totient_divisor', '--check', data=RESEARCH, lean=True),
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


# Each exact command kernel-checks generated sources and compares them with the
# source hashes in its receipt. Pin the raw inputs and the transitive Python
# driver digest measured by verify_checks. Take the union of project imports
# from those same verified sources before recording or updating these roots.
# Keep the reviewed Check independent of the live CHECKS entry so a changed
# command, input specification or output contract needs a new review.
REVIEWED_GENERATORS = {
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
}
