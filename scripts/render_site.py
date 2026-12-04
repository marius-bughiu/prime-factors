"""Render the GitHub Pages report from one benchmark run."""

import argparse
import json
import shutil
from html import escape
from math import log2
from pathlib import Path
from string import Template

ROOT = Path(__file__).resolve().parents[1]


def duration(seconds):
    if seconds < 0.01:
        return f'{seconds * 1000:.2f} ms'
    return f'{seconds:.2f} s'


def position_budget(done, required):
    total = int(required)
    if total.bit_length() > 64:
        return f'{done:,} positions evaluated · full sum needs at least 2<sup>{total.bit_length()-1}</sup>'
    return f'{done:,} of {total:,} positions'


def compact_count(value):
    if value.bit_length() <= 64:
        return f'{value:,}'
    return f'<abbr title="{value:,}">about 2<sup>{log2(value):.2f}</sup></abbr>'


def hasse_summary(work):
    if work["mode"] == "gaussian":
        return (f'{work["symbol_evaluations"]} Jacobi evaluations over {work["positions"]} positions'
                f' · {work["selector_tests"]} selector tests · signed traces {work["signed_traces"]}'
                f' · normalized coordinates {work["direction"]} · {work["gauss_iterations"]} comparison lattice iterations')
    if work["mode"] == "derivative":
        return (f'Pascal entry in row {compact_count(int(work["index"]))}, column {compact_count(int(work["column"]))}'
                f' · {work["binomials"]} binomial evaluations · {work["coefficient_bits"]} output bits'
                f' · residue {work["residue"]} · gcd {work["gcd"]}')
    text = (f'{work["terms"]} of {compact_count(int(work["required_terms"]))} coefficient terms'
            f' · index cap {work["max_index"]} · {work["exact_divisions"]} exact divisions'
            f' · {work["horner_updates"]} Horner updates · {work["coefficient_gcds"]} gcds')
    if work["readings"]:
        text += ' · shift, residue, gcd ' + ', '.join(
            f'({r["shift"]}, {r["residue"]}, {r["gcd"]})' for r in work["readings"])
    return text


def revision_label(record, repo):
    sha = escape(record['commit'], quote=True)
    label = f'<a href="{repo}/commit/{sha}">{sha[:7]}</a>' if repo else sha[:7]
    run = record.get('run_id')
    if repo and run:
        label += f' · <a href="{repo}/actions/runs/{escape(str(run), quote=True)}">workflow run</a>'
    return label


def case_row(result, repo=None):
    checked = result['verified']
    name = escape(result['id'])
    size = result['bits']
    status = 'Lean checked' if checked else 'Partial'
    cls = 'status' if checked else 'status partial'
    factors = ' × '.join(escape(x) for x in result['factors']) or 'None'
    evidence = (f'<a href="{escape(result["certificate"])}">Download Lean certificate</a>' if checked
                else '<span>Remaining cofactor(s)</span> <code>' + ' × '.join(map(escape, result['remaining'])) + '</code>')
    verification = duration(result['verification_seconds']) if checked else 'not run'
    if 'exclusion' in result:
        x = result['exclusion']
        if 'square_subsets_excluded' in x:
            claim = f'Lean excludes a square product for all {x["square_subsets_excluded"]:,} nonempty subsets.'
        elif 'low_budget' in x:
            claim = (f'Lean proves every probe with low correction within ±{compact_count(int(x["low_budget"]))} '
                     f'returns no factor at radix 2<sup>{x["exponent"]}</sup> with high correction {x["high"]}.')
        elif 'sum_tolerance' in x:
            claim = (f'For two 1,024-bit factors, Lean excludes every sum within '
                     f'{compact_count(int(x["sum_tolerance"]))} of the 647 centers '
                     f'using {x["bands"]} divisor intervals.')
        elif 'radix_exponent' in x:
            claim = (f'When both factors have at most {x["max_factor_bits"]:,} bits, Lean excludes '
                     f'remainder {escape(x["residue"])} modulo 2<sup>{x["radix_exponent"]}</sup>.')
        elif x.get('method') == 'shared multiplier interval union':
            claim = (f'Lean excludes factors in {x["interval_count"]:,} disjoint intervals '
                     f'containing {compact_count(int(x["positions"]))} integer positions.')
        elif x.get('method') == 'factor sum square tests':
            count = int(x['upper']) - int(x['lower']) + 1
            claim = (f'Lean excludes divisors at all {count:,} positions '
                     f'from {x["sums"]:,} possible factor sums.')
        elif x.get('method') == 'ordinary integer sum':
            count = int(x['upper']) - int(x['lower']) + 1
            claim = f'The ordinary integer sum bounds exclude divisors at all {count:,} positions in this interval.'
        elif 'lower' in x:
            count = int(x['upper']) - int(x['lower']) + 1
            claim = f'Lean proves that none of the {compact_count(count)} integers in the interval divides the input.'
        else:
            claim = f'Lean excludes every even factor gap through {int(x["max_gap"]):,}.'
        evidence += f'<p>{claim} <a href="{escape(x["proof"])}">Download exclusion proof</a></p>'
        verification = duration(x['verification_seconds']) + ' (exclusion proof)'
    if 'clipped_proof' in result:
        receipt = result['clipped_proof']
        evidence += (f'<p>More than {receipt["percent"]}% of the full equal-width wheel candidates '
                     f'can be discarded. <a href="{escape(receipt["proof"])}">Download the counting proof</a></p>')
    if 'carry_proof' in result:
        witness = result['carry_proof']
        evidence += f'<p><a href="{escape(witness["proof"])}">Download the signed-carry calculation</a></p>'
        verification += f' + {duration(witness["seconds"])} (carry calculation)'
    if 'schedule_proof' in result:
        sp = result['schedule_proof']
        if not checked:
            evidence += f'<p><a href="{escape(sp["proof"])}">Download the minimum-schedule proof</a></p>'
            verification = duration(sp['seconds']) + ' (schedule proof)'
        else:
            evidence += '<p>The certificate also proves the stated minimum schedule.</p>'
    if result['method'] == 'subgroup':
        w = result['subgroup']
        unit = 'base' if w['bases_tested'] == 1 else 'bases'
        count = f'Subgroup search · {w["bases_tested"]} {unit} tested · inclusive limit {w["max_base"]}'
        if w['status'] == 'split':
            count += f' · witness {w["witness_base"]}'
    elif result['method'] in ('reduced-order', 'cyclotomic'):
        if result['method'] == 'cyclotomic':
            w = result['cyclotomic']
            label = f'Cyclotomic period search · exponent N^{w["degree"]} − 1'
        else:
            w = result['reduced_order']
            label = 'Reduced-order search'
        count = (f'{label} · base {w["base"]} · {escape(w["outcome"])} · '
                 f'{w["entries_per_table"]} of {w["stride"]} entries built per table · '
                 f'{w["giants_probed"]} giant probes · {w["batch_gcds"]} batch gcds')
        if result['method'] == 'cyclotomic':
            count += f' · {w["halving_gcds"]} halving gcds'
        count += f' · search {duration(result["discovery_seconds"])}'
        if checked:
            verification += f' (certificate generation and replay {duration(result["certificate_seconds"])})'
    elif result['method'] == 'shared-smooth-powers':
        w = result['shared_smooth']
        def quantity(number, noun):
            return f"{number:,} {noun}{'s' if number != 1 else ''}"
        count = (f"Prime bound {w['bound']} · {escape(w['outcome'])} · "
                 f"{quantity(w['setup']['bases'],'setup gcd')} and {quantity(w['setup']['initial_powers'],'initial power')} "
                 f"({duration(w['setup']['seconds'])}) · {w['prefix_blocks']} prefix blocks, "
                 f"{w['tail_powers']} shared powers · {w['squares']:,} squares and "
                 f"{w['multiplies']:,} other modular multiplications · "
                 f"{w['prefix_gcds']+w['batch_gcds']} scan gcds · {duration(w['seconds'])}")
        if 'checkpoint' in w:
            for tag, label in [('checkpoint','full checkpoint sweep'),('fused','fused full power')]:
                c = w[tag]
                outcome = 'split' if c['divisor'] else 'no split'
                count += f" · {label} {outcome} ({quantity(c['pow_calls'],'power')}, {quantity(c['gcds'],'gcd')}, {duration(c['seconds'])})"
        if 'shared_smooth_receipt' in result:
            receipt = result['shared_smooth_receipt']
            count += (f" · for two distinct prime factors of at most {w['factor_bits']:,} bits each, "
                      f"both reduced predecessors have a prime divisor above {w['bound']:,}")
            evidence += f' · <a href="{escape(receipt["proof"])}">Download checked full-exponent gcd and exclusion</a>'
            sweep_time = duration(receipt['seconds']) + ' (full-exponent gcd)'
            verification = verification + ' + ' + sweep_time if checked else sweep_time
    elif result['method'] == 'reduced-smooth-readout':
        w = result['reduced_smooth']
        count = (f"Prime bound {w['bound']} · {w['bases']} of up to {w['base_limit']} bases tested · "
                 f"{w['initial_powers']} product-derived powers · {w['blocks']} prime-power updates "
                 f"({w['exponent_bits']:,} exponent bits) · {w['base_gcds']} base and "
                 f"{w['readout_gcds']} readout gcds · {escape(w['source'])} · {duration(w['seconds'])}")
        if w['accepted_base'] is not None:
            comp = w['ordinary']
            outcome = escape(comp['divisor']) if comp['divisor'] else 'no split'
            count += (f" · ordinary predecessor sweep at base {w['accepted_base']} returned {outcome} "
                      f"({comp['blocks']} updates, {comp['gcds']} checkpoint gcds, {duration(comp['seconds'])})")
        if 'reduced_smooth_receipt' in result:
            receipt = result['reduced_smooth_receipt']
            evidence += f' · <a href="{escape(receipt["proof"])}">Download checked sweep and gcd</a>'
            sweep_time = duration(receipt['seconds']) + ' (sweep and gcd)'
            verification = verification + ' + ' + sweep_time if checked else sweep_time
    elif result['method'] == 'near-smooth-sum':
        w = result['near_smooth_sum']
        ops = w['work']
        count = (f'Sum tolerance {compact_count(int(w["tolerance"]))} · {w["windows_checked"]} of '
                 f'{w["viable_windows"]} candidate bands visited · {ops["geometry_sqrts"]} geometry square roots')
        if ops['trace_windows']:
            count += f' · {ops["trace_windows"]} weighted traces · {ops["square_tests"]} square tests'
        if ops['lll_calls']:
            count += (f' · {ops["lll_calls"]} lattice reductions · {ops["integer_root_nodes"]:,} root nodes'
                      f' · {ops["divisor_tests"]} divisor tests')
        if w['unresolved_windows']:
            count += f' · {len(w["unresolved_windows"])} visited bands unresolved'
        if w['sum_error'] is not None:
            offset = int(w['sum_error'])
            if abs(offset) < 1000:
                count += f' · actual sum offset {offset:,}'
            else:
                count += f' · {abs(offset).bit_length()}-bit difference from the winning center'
    elif result['method'] == 'two-three-sum':
        w = result['two_three_sum']
        count = (f'Factor sums supported on 2 and 3 · {w["exponents_visited"]} exponents visited'
                 f' · {w["square_tests"]} square tests')
        if w['excluded_by_remainder_and_size']:
            count += ' · every such sum excluded by remainder and size'
        elif w['winning_exponent'] is not None:
            count += f' · exponent of 3 at the split {w["winning_exponent"]}'
    elif result['method'] == 'neighbor-smooth-sum':
        w = result['neighbor_smooth_sum']
        count = (f'Inverse difference guess {w["inverse_gap"]} · primes through {w["prime_limit"]:,}'
                 f' · candidate sum {w["smooth_part"]}'
                 f' · {w["remainder_checks"]:,} remainder checks · {w["square_tests"]} square tests')
    elif result['method'] == 'two-draw-sampling':
        w = result['two_draw_sampling']
        scope = 'full period' if w['full_period_scanned'] else 'bounded scan'
        count = (f'Two positive draws · {scope} through length {w["scanned_side"]:,}'
                 f' · {w["sum_gcd_tests"]:,} sum-table gcds · {w["rectangles_tested"]:,} rectangles')
        if w['first_hit_sum'] is not None:
            count += f' · first table factor {w["first_hit_gcd"]:,} at sum {w["first_hit_sum"]:,}'
        if w['best_a'] is not None:
            area = w['best_a'] * w['best_b']
            count += (f' · best lengths {w["best_a"]:,} × {w["best_b"]:,} with {w["best_hits"]:,}/{area:,} hits'
                      f' · cutoff gcd {w["cutoff_gcd"]:,}')
        if w['factor_source'] == 'sum_table':
            count += ' · factor recovered from the sum table'
    elif result['method'] == 'monotone-divisor-sampling':
        w = result['monotone_divisor_sampling']
        count = f'{w["gcd_tests"]:,} gcd tests · {w["proper_hits"]:,} proper hits'
        if w['best_end'] is not None:
            count += (f' · first hit at {w["first_hit"]:,} · best prefix had '
                      f'{w["best_hits"]:,} hits in {w["best_end"]:,} tests')
    elif result['method'] == 'midpoint-weights':
        w = result['midpoint_weights']
        count = (f'Weighted sums · {w["visited_orbits"]:,} of {w["total_orbits"]:,} remainder pairs'
                 f' · {w["candidate_traces"]:,} candidate sums · {w["square_tests"]:,} square tests')
    elif result['method'] == 'complete-offset-search':
        w = result['complete_offset']
        total = w['raw_pairs']
        schedule = f'at least 2<sup>{total.bit_length()-1}</sup>' if total.bit_length() > 64 else f'{total:,}'
        count = (f"Complete offset range · {w['visited_pairs']:,} of {schedule} candidate pairs visited"
                 f" · {w['integer_square_roots']:,} integer square roots")
        if w.get('skipped_pairs'):
            count += f" · {w['skipped_pairs']:,} further pairs skipped by the offset filter"
    elif result['method'] == 'offset-winner-window':
        w = result['offset_winner_window']
        count = (f"Multiplier coordinates · {w['visited_pairs']:,} visits · {w['coordinate_rows']:,} coordinate rows"
                 f" · {w['square_tests']:,} square tests · {w['proper_hits']:,} successful positions")
        if w['exhaustive']:
            count += ' · full coordinate range exhausted'
        else:
            count += (f" · visit budget {w['max_visits']:,}"
                      f" · upper bound on remaining visits {compact_count(w['unvisited_upper'])}")
    elif result['method'] == 'offset-coordinate-gaps':
        w = result['offset_coordinate_gaps']
        band = 'Chord' if w['tilted'] else 'Horizontal'
        scope = 'full coordinate range' if w['all_vectors'] and w['schedule_exhausted'] else 'sampled coordinates'
        candidates = compact_count(w['candidate_lower'])
        if w['candidate_lower'] != w['candidate_upper']:
            candidates += '–' + compact_count(w['candidate_upper'])
        count = (f"{band} intervals · {w['vectors']:,} coordinate pairs ({scope})"
                 f" · {w['empty_intervals']:,} of {w['intervals']:,} intervals empty"
                 f" · {candidates} candidate positions"
                 f" · {w['tested_positions']:,} positions checked with a budget of {w['max_tests']:,}"
                 f" · {w['untested_intervals']:,} intervals still have unchecked positions")
        if 'lift_setup' in w:
            digits = 'original precision' if w['split_only'] else 'lifted precision'
            setup = w['lift_setup']
            count += (f" · {w['classes']:,} residue classes at {digits}"
                      f" · {w['coprime_tests']:,} tested positions passed the gcd check"
                      f" · {setup.get('class_inverses', 0):,} inverses for the divisor classes")
            if setup.get('class_pairs'):
                count += (f" · {setup['class_pairs']:,} class pairs considered"
                          f" · {setup.get('crt_inverses', 0):,} inverses to combine them")
    elif result['method'] == 'offset-arc-lines':
        w = result['offset_arc_lines']
        scope = 'full coordinate range' if w['all_vectors'] and w['schedule_exhausted'] else 'sampled coordinates'
        count = (f"Projected lines · {w['vectors']:,} coordinate pairs ({scope})"
                 f" · {w['tests']:,} of {compact_count(w['scheduled'])} scheduled tests"
                 f" · {w['tested_lines']:,} lines, {w['tested_points']:,} isolated points"
                 f" and {w['tested_vertical']:,} vertical slices"
                 f" · {w['discriminant_roots']:,} discriminant square roots")
    elif result['method'] == 'offset-tangent-cover':
        w = result['offset_tangent_cover']
        scope = 'full coordinate range' if w['all_vectors'] and w['schedule_exhausted'] else 'sampled coordinates'
        count = (f"Tangent arcs · {w['vectors']:,} coordinate pairs ({scope})"
                 f" · {w['visited_arcs']:,} of {compact_count(w['planned_arcs'])} arcs visited"
                 f" · {w['singletons_tested']:,} single positions and {w['line_equations']:,} line equations"
                 f" · {w['epoch_roots']:,} square roots and {w['width_cube_roots']:,} cube roots to plan arcs")
    elif result['method'] == 'weighted-divisor-exclusion':
        w = result['weighted_divisor_exclusion']
        count = (f'Weighted divisor interval · {w["tested_traces"]:,} of {w["total_traces"]:,} weighted sums checked'
                 f' · {w["modular_rejections"]:,} rejected by residues · {w["square_tests"]:,} integer square tests'
                 f' · {w["remaining_traces"]:,} weighted sums untested')
    elif result['method'] == 'adaptive-quartic-cover':
        w = result['adaptive_quartic_cover']
        counts = w['work']
        count = (f'{counts["lll_calls"]:,} lattice reductions covered {counts["covered_chunks"]:,} chunks'
                 f' · {counts["root_polynomials"]:,} polynomials checked for integer roots'
                 f' · {compact_count(w["covered_odd_positions"])} odd positions checked'
                 f' · {compact_count(w["unvisited_odd_positions"])} unvisited')
    elif result['method'] == 'divisor-product-derivative':
        w = result['divisor_product_derivative']
        digit = w['digit']
        count = (f"{digit['products']} product{'s' if digit['products'] != 1 else ''} evaluated modulo a {digit['modulus_bits']:,}-bit integer"
                 f" · {digit['candidates']:,} odd candidates per evaluation"
                 f" · {compact_count(int(digit['remaining']))} unvisited"
                 f" · {w['through_sqrt']['candidates']:,} slots in the capped square-root prefix"
                 f" · {w['trial']['divisions']:,} trial divisions in the comparison")
        if digit['factor_sum'] is not None:
            count += f" · recovered factor sum {escape(digit['factor_sum'])}"
    elif result['method'] == 'paired-divisor-windows':
        w = result['paired_divisor_windows']
        left, right, combined = w['ordinary']
        count = (f"One reduction for both windows · divisors {', '.join(map(str, w['divisors'])) or 'none'}"
                 f" · height {w['height']:,} against bound {w['height_bound']:,}"
                 f" · separate ordinary heights {left['height']:,} and {right['height']:,}"
                 f" · ordinary enclosing-window height {combined['height']:,}")
    elif result['method'] in ('sifted-divisor-window', 'rounded-sifted-window'):
        w = result[result['method'].replace('-', '_')]
        ref = w['reference']
        if w['denominator_gcd'] != 1:
            count = f"Degree-six wheel denominator shares gcd {w['denominator_gcd']:,} with the input"
            if w['denominator_factor']:
                count += f" · proper divisor {w['denominator_factor']:,} recovered before lattice reduction"
        else:
            basis = 'Rounded Chebyshev wheel' if w.get('rounded') else 'Wheel'
            reference = 'ordinary sifted' if w.get('rounded') else 'ordinary centered'
            count = (f"{basis} modulo 105, degree {w['degree']} · {compact_count(w['progression_size'])} odd positions"
                     f" · shift {w['shift']} · sifted height {'passed' if w['short'] else 'missed'}"
                     f" · {reference} height {'passed' if ref['short'] else 'missed'}"
                     f" · {w['work']['lll_swaps']:,} and {ref['work']['lll_swaps']:,} row swaps"
                     f" · {w['work']['modular_evaluations']:,} sifted modular evaluations"
                     f" · {reference} comparison took {duration(w['reference_seconds'])}")
    elif result['method'] == 'binomial-divisor-window':
        w = result['binomial_divisor_window']
        ref = w['reference']
        basis = 'Centered binomial' if w.get('centered', False) else 'One-sided binomial'
        count = (f"{basis}, degree {w['degree']} · {compact_count(w['progression_size'])} odd positions"
                 f" · binomial height {'passed' if w['short'] else 'missed'}"
                 f" · Chebyshev height {'passed' if ref['short'] else 'missed'}"
                 f" · {w['work']['lll_swaps']:,} and {ref['work']['lll_swaps']:,} row swaps"
                 f" · matching Chebyshev comparison took {duration(w['reference_seconds'])}")
    elif result['method'] == 'chebyshev-divisor-window':
        w = result['chebyshev_divisor_window']
        ordinary = w['ordinary']
        count = (f"Two quartic bases on {compact_count(w['progression_size'])} odd positions"
                 f" · Chebyshev height {compact_count(w['height'])} ({'passes' if w['short'] else 'fails'})"
                 f" · ordinary height {compact_count(ordinary['height'])} ({'passes' if ordinary['short'] else 'fails'})"
                 f" · {w['work']['lll_reductions']:,} and {ordinary['work']['lll_reductions']:,} size reductions")
        if 'exclusion' in result:
            count += f" · {result['exclusion']['certified_blocks']} certified polynomial pieces"
    elif result['method'] == 'higher-divisor-window':
        w = result['higher_divisor_window']
        count = (f'Degree {w["degree"]} at a prescribed location · {compact_count(w["progression_size"])} odd positions'
                 f' · {w["work"]["lll_swaps"]:,} row swaps · {w["work"]["lll_reductions"]:,} size reductions')
    elif result['method'] == 'quartic-three-row':
        w = result['quartic_three_row']
        counts = w['work']
        count = (f'Three-row comparison · {w["visited_blocks"]:,} windows visited'
                 f' · {compact_count(w["unvisited_blocks"])} unvisited'
                 f' · {counts["proper_gcds"]:,} hits in {counts["triples_tested"]:,} three-row tests'
                 f' · {counts["four_row_proper_gcds"]:,} hits in {counts["four_row_gcds"]:,} four-row tests')
    elif result['method'] == 'quartic-minor-gcd':
        w = result['quartic_minor_gcd']
        count = (f'Quartic determinant coefficients · {w["visited_blocks"]:,} windows visited'
                 f' · {compact_count(w["unvisited_blocks"])} unvisited · {w["work"]["normalized_minor_gcds"]:,} gcds'
                 f' · {w["work"]["proper_gcds"]:,} proper divisors returned')
    elif result['method'] == 'quartic-basis-translation':
        w = result['quartic_basis_translation']
        count = (f'Translated quartic bases · {w["visited_blocks"]:,} windows visited'
                 f' · {compact_count(w["unvisited_blocks"])} unvisited · {w["work"].get("lll_swaps", 0):,} row swaps'
                 f' · {w["work"].get("joint_mod2_exclusions", 0):,} windows rejected by parity'
                 f' · {w["work"].get("divisor_tests", 0):,} divisibility tests')
    elif result['method'] == 'quartic-window-extension':
        w = result['quartic_window_extension']
        ratio = w['progression_size'] / w['previous_progression_size']
        count = (f'Extended quartic interval · {ratio:.2f}× the original odd positions'
                 f' · {w["initial_lll_calls"]} initial lattice reduction · {w["additional_lll_calls"]} additional'
                 f' · {w["sign_evaluations"]:,} polynomial sign evaluations · {w["certified_blocks"]} certified pieces')
    elif result['method'] == 'quartic-divisor-window':
        w = result['quartic_divisor_window']
        count = (f'Quartic divisor interval · {compact_count(w["progression_size"])} odd positions'
                 f' · {w["lll_reductions"]:,} lattice reductions and {w["lll_swaps"]:,} row swaps'
                 f' · {w["integer_root_nodes"]:,} root-isolation nodes · {w["divisor_tests"]:,} divisibility tests')
    elif result['method'] == 'arbitrary-divisor-window':
        w = result['arbitrary_divisor_window']
        count = (f'Prescribed divisor interval · {compact_count(w["interval_size"])} integers'
                 f' · weighted sums spaced by {w.get("trace_stride", 2)}'
                 f' · {w["convergent_steps"]:,} continued-fraction steps to choose weights'
                 f' · {w["endpoint_tests"]:,} endpoints checked · {w["square_tests"]:,} discriminant square tests'
                 f' · {w["divisor_tests"]:,} direct divisibility checks')
    elif result['method'] == 'offset-factor-blocks':
        w = result['offset_factor_blocks']
        base = 'shifted' if w['shifted'] else 'floor-root'
        count = (f"Smaller-factor intervals · {compact_count(w['visited_blocks'])} of {compact_count(w['total_blocks'])}"
                 f" {base}-base blocks covered (budget {compact_count(w['max_blocks'])})"
                 f" · {compact_count(w['unvisited_blocks'])} blocks unvisited"
                 f" · {w['gauss_iterations']:,} basis reduction steps"
                 f" · {w['scanned_charts']:,} of {w['unique_charts']:,} distinct coordinate pairs scanned"
                 f" · {w['tested_positions']:,} positions tested (budget {w['max_tests']:,})")
        if w.get('coalesce'):
            count += (f" · {w['endpoint_reductions']:,} endpoint reductions"
                      f" · {w['guide_tests']:,} guide tests and {w['guide_interval_roots']:,} guide square roots")
            lower = w['untested_chart_positions_lower']
            upper = w['untested_chart_positions_upper']
            if lower == upper:
                position_count = f"{compact_count(lower)} (exact count)"
            else:
                position_count = f"{compact_count(lower)} to {compact_count(upper)} (lower and upper bounds)"
            count += (f" · {position_count} untested offset positions passing the residue and signed gap-band filters"
                      " across the full scanned coordinate windows")
            if w['max_reductions'] is not None:
                count += f" · endpoint reduction budget {w['max_reductions']:,}"
            if w.get('from_end'):
                count += (" · counted from the end at the integer square root"
                          f" · {compact_count(w['unvisited_prefix_blocks'])} earlier blocks and"
                          f" {compact_count(w['unvisited_suffix_blocks'])} later blocks unvisited")
        if w['untested_intervals']:
            count += f" · {w['untested_intervals']:,} intervals in scanned pairs still have unchecked positions"
    elif result['method'] == 'offset-trace-words':
        w = result['offset_trace_words']
        if w['outcome'] == 'word_cap':
            count = (f"Trace bit masks · required width {compact_count(w['word_bits_required'])} bits"
                     f" exceeds the {w['max_word_bits']:,}-bit cap · no coordinates visited")
        else:
            count = (f"Trace bit masks · {w['raw_pairs']:,} coordinate pairs, {w['parity_positions']:,} parity positions"
                     f" · {w['mask_entries']:,} mask entries prepared · {w['word_intersections']:,} intersections"
                     f" · {w['residue_survivors']:,} survivors · {w['square_tests']:,} square tests")
            if w['unvisited_upper']:
                count += f" · at most {compact_count(w['unvisited_upper'])} coordinate pairs unvisited"
    elif result['method'] == 'offset-crt':
        w = result['offset_crt']
        total = w['total_tuples']
        available = f'at least 2<sup>{total.bit_length()-1}</sup>' if total.bit_length() > 64 else f'{total:,}'
        count = (f"Reconstruction from remainders · {w['visited_tuples']:,} of {available} combinations tried"
                 f" · {w['convergents']:,} continued-fraction steps · {w['square_tests']:,} square tests")
        if 'wheel_work' in w:
            selection = w['wheel_work']
            subsets = selection.get('left_subsets', 0) + selection.get('right_subsets', 0)
            count += f" · prime selection examined {subsets:,} subsets and tried {selection['trial_divisions']} divisors"
    elif result['method'] in ('offset-lattice-batches', 'offset-row-geometry'):
        geometry = result['method'] == 'offset-row-geometry'
        w = result['offset_row_geometry'] if geometry else result['offset_lattice']
        label = 'Lattice search with lifted residues' if geometry else 'Lattice search'
        count = (f"{label} · {w['completed_batches']:,} groups completed"
                 f" · {compact_count(w['unfinished_batches'])} groups unfinished"
                 f" · {w['rows']:,} rows · {w['point_visits']:,} candidate visits · {w['square_tests']:,} square tests")
        if geometry:
            count += (f" · {compact_count(w['total_batches'])} scheduled groups with lifted residues"
                      f" · {compact_count(w['baseline_batches'])} in the original schedule"
                      f" · {w['second_digit_checks']:,} second-digit checks during the scan")
        if 'normalized_mod_tests' in w:
            count += (f" · {w['normalized_mod_tests']:,} normalized-row divisibility checks"
                      f" · {w['determinant_rejections']:,} determinant rejections"
                      f" · {w['valuation_rejections']:,} valuation rejections")
    elif result['method'] in ('offset-dyadic', 'offset-prime-power'):
        dyadic = result['method'] == 'offset-dyadic'
        w = result['offset_dyadic'] if dyadic else result['offset_prime_power']
        total = w['total_tuples']
        available = f'at least 2<sup>{total.bit_length()-1}</sup>' if total.bit_length() > 64 else f'{total:,}'
        visited = w['visited_tuples'] if dyadic else w['visited']
        name_of_search = 'Separate searches by denominator parity' if dyadic else 'Odd prime-power search'
        count = f"{name_of_search} · {visited:,} of {available} combinations · {w['square_tests']:,} square tests"
    elif result['method'] == 'offset-rows':
        w = result['offset_rows']
        tested = w['search']['square_tests']
        count = (f"Grouped offset search · {w['raw']:,} eligible offsets"
                 f" · {w['both_axes']:,} candidates after local tests"
                 f" · {tested:,} discriminants checked")
    elif result['method'] == 'grouped-norm':
        w = result['grouped_norm']
        count = (f"Product-selected multiplier · {w['square_tests']} square tests"
                 f" · {int(w['eligible_multipliers']):,} eligible multipliers"
                 f" · discovery {duration(result['discovery_seconds'])}")
    elif result['method'] == 'projected-level-sieve':
        w = result['projected_levels']
        count = (f'One positive group modulo 2<sup>{int(w["radix"]).bit_length()-1}</sup>'
                 f' · {w["work"]["level_positions_covered"]:,} of {w["total_levels"]:,} trace values checked'
                 f' · {w["work"].get("levels_isolated", 0):,} equations sent to root isolation')
    elif result['method'] in ('unit-quartic', 'centered-quartic'):
        w = result[result['method'].replace('-', '_')]
        if result['method'] == 'centered-quartic':
            label, exponent = 'positive', w['radix_exponent']
        else:
            label, exponent = 'signed', int(w['radix']).bit_length()-1
        count = (f'One {label} remainder group modulo 2<sup>{exponent}</sup>'
                 f' · {w["work"].get("integer_root_nodes", 0):,} root-isolation nodes'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'quartic-factor-lanes':
        w = result['quartic_factor_lanes']
        total = w['total_orbits']
        available = (f'{total:,}' if total.bit_length() <= 64 else
                     f'at least 2<sup>{total.bit_length()-1}</sup>')
        label = 'sign groups' if w.get('signed') else 'remainder pairs'
        count = (f'Degree {2*w["power"]} equations · {w["visited_orbits"]:,} of {available} {label} searched'
                 f' · {w["work"].get("lll_calls", 0):,} LLL calls'
                 f' · {w["work"].get("integer_root_nodes", 0):,} root-isolation nodes'
                 f' · search {duration(result["discovery_seconds"])}')
        if w.get('signed'):
            count += f' · {w["ordinary_covered_orbits"]:,} ordinary remainder pairs covered'
        if w.get('unit_residue'):
            count += ' · tested factor remainder 1'
        basis_labels = {'newton': 'Newton polynomial', 'gap-newton': 'factor-gap coordinates',
                        'dickson-newton': 'Dickson polynomials in the factor gap'}
        if w.get('basis') in basis_labels:
            count += ' · '+basis_labels[w['basis']]
    elif result['method'] == 'midpoint-slope-batches':
        w = result['midpoint_slope_batches']
        counts = w['work']
        count = (f'CRT half sums · {w["visited_slopes"]:,} slopes searched · '
                 f'{counts.get("candidate_traces", 0):,} candidate sums · '
                 f'{counts.get("square_tests", 0):,} square tests')
        if w.get('geometry') == 'hexagon_slope':
            count += f' · compared {counts["radix_candidates"]} radices by slope count'
        if w.get('curve'):
            count += ' · curved interval'
        if w['outcome'] == 'half_list_limit':
            count += (f' · next list requires {counts["next_half_size"]:,} entries'
                      f' · limit {w["max_half_entries"]:,}')
    elif result['method'] == 'class-orders':
        w = result['class_orders']
        count = (f'Class orders · {w["windows"]:,} interval searches · {w["compositions"]:,} form compositions'
                 f' · {escape(w["outcome"])}')
    elif result['method'] == 'modular-hyperbola':
        w = result['hyperbola']
        radix = f' · radix {w["radix"]:,}' if 'radix' in w else ''
        count = (f'Balanced-interval modular search{radix} · {w["low_classes"]:,} low residue classes'
                 f' · {w["modular_hits"]:,} candidate products · {w["euclidean_steps"]:,} Euclidean steps'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'twelve-rectangle':
        w = result['twelve_rectangle']
        row = w['runs'][w['primary']]
        count = (f'Signed divisor rectangle · {w["baby_count"]:,} baby seeds × {w["giant_count"]:,} centers'
                 f' · {row["guaranteed_odd_candidates"]:,} consecutive odd candidates'
                 f' · {row.get("row_gcds", 0):,} row gcds · {escape(row["source"])}')
    elif result['method'] == 'quotient-search':
        w = result['quotient_search']
        kind = 'Factor intervals'
        if 'max_width' in w:
            kind = 'Maximum-width parallel strips' if w['max_width'] else 'Equal-area parallel strips'
        count = (f'{kind} · wheel {w["wheel"]} · {w["blocks"]:,} initial strips · '
                 f'{w["bisected"]:,} bisections · {w["quadratic_solves"]:,} quadratics · '
                 f'{w["euclidean_steps"]:,} Euclidean steps')
    elif result['method'] == 'pell-local-windows':
        w = result['pell_windows']
        count = (f'Continued fractions · {w["steps"]:,} of {w["max_steps"]:,} steps · '
                 f'{w["pairs"]:,} pairs up to {w["depth"]} rows apart · '
                 f'{w["candidates"]:,} candidates · {w["root_tests"]:,} square-root tests')
    elif result['method'] == 'pell-pairs':
        w = result['pell_pairs']
        count = (f'Continued fractions · {w["prime_gcds"]} auxiliary prime checks · '
                 f'{w["walks"]} walks · {w["centers"]} centers · {w["cycles"]} triangles · '
                 f'{w["steps"]:,} of {w["max_steps"]:,} steps')
    elif result['method'] == 'weighted-base':
        w = result['weighted_base']
        selection = w['selection_work']
        count = (f'Base selection · {selection["bases_tested"]:,} of {w["max_primes"]:,} primes tested'
                 f' · combined order {escape(selection["combined_order"])}'
                 f' · {escape(w["outcome"].replace("_", " "))}')
    elif result['method'] == 'geometric-precision-readout':
        search = result['geometric_precision_readout']
        count = (f'{compact_count(int(search["retained"]))} sum positions · term cap {search["max_terms"]:,}'
                 f' · multiplicity cap {search["probe"]["cap"]} · {escape(search["outcome"].replace("_", " "))}')
        if search['multiplicity'] is not None:
            count += f' · {search["multiplicity"]} matches per prime · precision {search["precision"]}'
        if search['lattice'] is not None:
            count += f' · dimension {search["lattice"]["dimension"]} · {len(search["roots"])} in-range roots'
        if search['work']['unvisited']:
            count += f' · {compact_count(int(search["work"]["unvisited"]))} retained sums unvisited'
    elif result['method'] == 'geometric-wheel-readout':
        search = result['geometric_wheel_readout']
        count = (f'{compact_count(int(search["total_terms"]))} of {compact_count(int(search["dense_terms"]))} sums retained'
                 f' · grid width {compact_count(search["required_width"])} · cap {search["max_block_width"]:,}'
                 f' · {search["block_evaluations"]:,} block values · {search["scalar_products"]:,} lane evaluations'
                 f' · {escape(search["outcome"].replace("_", " "))}')
        if search['work']['unvisited_terms']:
            count += f' · {compact_count(int(search["work"]["unvisited_terms"]))} retained sums unvisited'
    elif result['method'] == 'geometric-lifted-readout':
        search = result['geometric_lifted_readout']
        work = search['work']
        count = (f'Base {search["base"]} · {compact_count(int(search["total_terms"]))} sum positions'
                 f' · required degree {compact_count(search["required_width"])} · cap {search["max_block_width"]:,}')
        ops = search.get('block_work')
        if ops:
            count += (f' · {work["setup_powers"]} setup powers · {ops["root_polynomials"]} polynomial'
                      f' · {ops["scalar_products"]} signed targets · {ops["block_evaluations"]:,} block values'
                      f' · {ops["tail_terms"]:,} tail terms · {work["sample_gcds"]} sample gcds')
            count += (f' · all three targets {duration(search["eager_seconds"])}'
                      f' · checked readings against {escape(search["reference"].replace("_", " "))}'
                      f' evaluation at the transported base')
            comparison = search.get('reflected')
            if comparison:
                count += (f' · reflected setup checked {comparison["denominators"]:,} denominators'
                          f' in {comparison["batch_gcds"] + comparison["scan_gcds"]} gcds'
                          f' · {comparison["inversions"]} batch inversions'
                          f' · reflected search {duration(comparison["seconds"])}'
                          f' vs tree {duration(result["discovery_seconds"])}')
        elif work['unvisited_terms']:
            count += f' · zero setup powers · {compact_count(work["unvisited_terms"])} unvisited'
    elif result['method'] == 'geometric-readout-blocks':
        search = result['geometric_readout_blocks']
        count = (f'Base {search["base"]} · {compact_count(int(search["total_terms"]))} original terms'
                 f' · required baby degree {compact_count(search["required_width"])}'
                 f' · degree cap {search["max_block_width"]:,}')
        block = search.get('block_work')
        if block:
            count += (f' · {block["baby_roots"]:,} baby roots across {block["root_polynomials"]} trees'
                      f' · {block["scalar_products"]} products modulo N³'
                      f' · {block["block_evaluations"]:,} block values · {block["tail_terms"]:,} scalar tail terms'
                      f' · {block["grid_inversions"]} grid inversions')
            if search['matched_readings']:
                count += (f' · all seven coefficients agree with direct evaluation'
                          f' ({duration(search["direct_seconds"])})')
        elif search['work']['unvisited_terms']:
            count += f' · {compact_count(search["work"]["unvisited_terms"])} original terms unvisited'
        comparisons = search.get('adaptive_comparisons', {})
        if comparisons and not block:
            count += ' · neither adaptive method began a scalar product'
        for mode, run in comparisons.items():
            ops = run['block_work']
            if ops:
                count += (f' · {mode.replace("_", "-")} {ops["square_products"]} products modulo N²'
                          f' and {ops["cube_products"]} modulo N³ ({duration(run["seconds"])})')
            if ops and run['quadratic'] is None:
                count += ' · finished at the linear reading'
    elif result['method'] == 'geometric-sum-binary':
        search = result['geometric_sum_binary']
        work = search['work']
        dense = search['dense_comparison']
        count = (f'Base {search["base"]} · {len(search["accepted_mod_32"])} sum residues modulo 32'
                 f' · {len(search["lanes"])} progressions · {compact_count(int(search["dense_terms"]))} dense terms'
                 f' · {compact_count(int(search["total_terms"]))} after filtering'
                 f' · {work["terms"]:,} visited · global cap {search["max_terms"]:,}'
                 f' · dense comparison {escape(dense["outcome"].replace("_", " "))}')
        if work['unvisited_terms']:
            count += f' · {compact_count(work["unvisited_terms"])} eligible terms unvisited'
        else:
            count += (f' · {work["modular_powers"]} modular powers · {work["jet_updates"]:,} coefficient updates'
                      f' · {work["quotient_gcds"]:,} quotient gcds · {work["square_tests"]} square tests')
        if search['winning_sum'] is not None:
            count += f' · factor sum {escape(search["winning_sum"])}'
    elif result['method'] == 'geometric-sum-readout':
        search = result['geometric_sum_readout']
        w = search['work']
        count = (f'Base {search["base"]} · {w["terms"]:,} of {compact_count(int(search["total_terms"]))} '
                 f'product terms · cap {search["max_terms"]:,}')
        if w['unvisited_terms']:
            count += f' · {compact_count(w["unvisited_terms"])} unvisited'
        else:
            count += (f' · {w["jet_updates"]:,} coefficient updates · {w["coefficient_gcds"]} coefficient gcds'
                      f' · {w["quotient_gcds"]} quotient gcds · {w["square_tests"]} square tests')
        if search['winning_index'] is not None:
            count += f' · factor sum at index {search["winning_index"]}'
        if search['quotient_hits']:
            count += ' · proper gcd at k = ' + ', '.join(str(hit['k']) for hit in search['quotient_hits'])
        if search['equal_hits']:
            count += ' · full gcd at k = ' + ', '.join(str(hit['k']) for hit in search['equal_hits'])
    elif result['method'] == 'lifted-period-trace':
        run = result['lifted_period_trace']
        stock, direct, recurrence = (run['methods'][name] for name in ('stock', 'direct', 'recurrence'))
        count = (f'{recurrence["right_built"]:,} stored entries · {recurrence["lookups"]:,} lookups'
                 f' · {recurrence["signature_multiplications"]:,} modular multiplications using the recurrence'
                 f' · {direct["signature_multiplications"]:,} with direct keys'
                 f' · {stock["signature_multiplications"]:,} in the original join')
    elif result['method'] == 'lifted-period-join':
        search = result['lifted_period_join']
        work = search['work']
        plan = search['feasible_plan'] or search['best_plan']
        count = (f'{escape(search["outcome"].replace("_", " "))} · {work["right_built"]:,} entries built'
                 f' · {work["left_visited"]:,} rows visited · {work["lookups"]:,} lookups')
        if plan:
            count += (f' · planned {compact_count(plan["right_entries"])} entries'
                      f' and at most {compact_count(plan["lookup_bound"])} lookups')
    elif result['method'] == 'cyclotomic-small-norm':
        work = result['cyclotomic_small_norm']
        ordinary = work['ordinary']
        count = (f'W = {work["stride"]} and mod 5 leave {work["before"]} sums. '
                 f'The N+5 check leaves {work["survivors"]}. '
                 f'Both sum searches use {work["setup_roots"]} boundary root and {work["upper_divisions"]} division. '
                 f'The searches use {work["discriminant_tests"]} discriminant test with the probe, '
                 f'{ordinary["discriminant_tests"]} without. '
                 f'Fermat uses {work["fermat_setup_roots"]} boundary root and {work["fermat_tests"]} midpoint tests.')
    elif result['method'] == 'cyclotomic-sum-lift':
        work = result['cyclotomic_sum_lift']
        count = (f'{escape(work["outcome"].replace("_", " "))} · base {work["base"]:,}'
                 f' · {work["square_tests"]} square tests')
        if work.get('probe_certificate'):
            url = escape(work['probe_certificate']['proof'], quote=True)
            count += f' · <a href="{url}">Power test proof</a>'
    elif result['method'] in ('high-word-suffix-ranking', 'fractional-word-ranking'):
        work = result[result['method'].replace('-', '_')]
        method = 'Ranked sum' if work['strategy'] == 'ranked' else 'First remainder-compatible Fermat guess'
        count = (f'{method} · {work["table_entries"]:,} local entries · {work["rows"]:,} positions · '
                 f'setup square roots {work["setup_roots"]:,} · final square tests {work["square_tests"]:,} · '
                 f'Fermat using the ranking’s total root budget {"hit" if work["equal_budget_factor"] else "missed"}')
        if result['method'] == 'fractional-word-ranking':
            count += (f' · {work["table_lookups"]:,} root-table reads · reusable table of '
                      f'{work["root_table_entries"]:,} small roots')
    elif result['method'] == 'high-word-sum-ranking':
        work = result['high_word_sum_ranking']
        count = (f'Compared two proposed sums · setup square roots {work["setup_roots"]:,} · '
                 f'final square tests {work["square_tests"]:,} · '
                 f'first ordinary Fermat midpoint {"hit" if work["fermat_factor"] else "missed"}')
    elif result['method'] == 'fixed-window-digit-packing':
        work = result['fixed_window_digit_packing']
        count = (f'{work["candidate_positions"]:,} candidate positions · '
                 f'{work["table_entries"]:,} table entries modulo {work["modulus"]:,} · '
                 f'surviving sums {work["survivors"]:,} · boundary square roots {work["boundary_square_roots"]:,}'
                 f' · discriminant square tests {work["discriminant_square_tests"]:,}')
    elif result['method'] == 'weighted-square-subsets':
        search = result['weighted_square_subsets']
        work = search['work']
        count = (f'{work["covered_subsets"]:,} combinations covered · '
                 f'{work["square_subsets"]:,} square products')
        if search['minimum_rows'] is not None:
            count += f' · shortest successful combination used {search["minimum_rows"]} rows'
        if 'unique_subset' in result:
            witness = result['unique_subset']
            evidence += (f'<p><a href="{escape(witness["proof"])}">Proof that only this subset works</a></p>')
            verification += f' + {duration(witness["verification_seconds"])} (uniqueness proof)'
    elif result['method'] == 'weighted-square-triples':
        checks = result['weighted_square_triples']
        count = (f'{checks["work"]["triple_tests"]:,} triples · '
                 f'{checks["work"]["extra_single_tests"]:,} comparison single tests · '
                 f'{checks["subsets"]["square_subsets"]:,} square products among '
                 f'{checks["subsets"]["nonempty_subsets"]:,} nonempty subsets')
    elif result['method'] == 'weighted-square-menu':
        runs = result['weighted_square_menu']
        hybrid = runs['hybrid']
        sieved = runs['sieved_ordinary']['work']
        count = (f'Combined search · {hybrid["work"]["pair_tests"]} paired square tests'
                 f' · {hybrid["work"]["extra_single_tests"]} extra single tests'
                 f' · sieved comparison used {sieved["extra_single_tests"]} roots'
                 f' across {sieved["screened_single_labels"]} labels')
    elif result['method'] == 'affine-excess':
        search = result['affine_excess']
        work = search['work']
        count = (f'{work["distinct_labels"]:,} distinct affine rows · {work["pairs"]:,} pairs visited'
                 f' · {search["remaining_pairs"]:,} pairs remaining · {work["joint_square_tests"]:,} joint square tests'
                 f' · {work["pair_gcds"]:,} sign gcds · {search["small_baseline_weights"]:,} small weights compared')
        if 'ordinary' in search['hits']:
            count += ' · first ordinary Fermat test also split this input'
    elif result['method'] == 'weighted-square-pair':
        work = result['weighted_square_pair']
        match = 'square' if work['square'] else 'nonsquare'
        count = f'2 weighted labels · 1 excess-product test ({match}) · {work["gcd_tests"]} gcds'
    elif result['method'] == 'memory-partition-sum':
        search = result['memory_partition_sum']
        work = search['work']
        count = (f'{work["right_built"]:,} entries stored · {work["left_visited"]:,} rows visited'
                 f' · {compact_count(work["left_unvisited"])} unvisited · {escape(search["outcome"].replace("_", " "))}')
        if search.get('capacity_certificate'):
            url = escape(search['capacity_certificate']['proof'], quote=True)
            count += f' · <a href="{url}">Table bound proof</a>'
    elif result['method'] == 'factor-sum-quantile':
        plan = result['factor_sum_quantile']
        runs = plan['runs']
        count = (f'{compact_count(int(runs["inner"]["positions"]))} central sums out of '
                 f'{compact_count(int(runs["full"]["positions"]))} · {plan["max_right"]:,} entries allowed per run')
        for label in ('full', 'inner', 'outer'):
            row = runs[label]
            count += f' · {label} {escape(row["outcome"].replace("_", " "))} after {row["left_visited"]:,} visits'
    elif result['method'] in ('streamed-sum-join', 'trace-folded-right'):
        search = result[result['method'].replace('-', '_')]
        work = search['work']
        count = (f'{escape(search["outcome"].replace("_", " "))} · '
                 f'{work["right_built"]:,} right entries built · {work["left_visited"]:,} left rows visited'
                 f' · {"reverse" if work["reverse"] else "forward"} order · {work["square_tests"]} square tests')
        if work['right_potential'] is not None:
            count += (f' · required table {compact_count(work["right_potential"])} · cap {work["max_right"]:,}'
                      f' · {compact_count(work["left_unvisited"])} left rows unvisited')
        if result['method'] == 'trace-folded-right' and work['right_potential'] is not None:
            count += (f' · unfolded table {compact_count(work["ordinary_right_potential"])}'
                      f' · {work["trace_gcds"]} trace gcds')
    elif result['method'] == 'collision-gap-readout':
        search = result['collision_gap_readout']
        work = search['work']
        count = (f'{escape(search["outcome"].replace("_", " "))} · list cap {search["list_cap"]:,}'
                 f' · candidate cap {search["candidate_cap"]:,} · trial-divisor cap {search["trial_cap"]:,}')
        if search.get('probes'):
            count += f' · {len(search["probes"])} bases screened'
        if work.get('signature_matches') is not None:
            count += f' · {work["signature_matches"]:,} matches · {work["square_tests"]} candidate square tests'
        if 'collision_gap' in work:
            gap = work['collision_gap']
            count += f' · common gap {escape(gap["gap"])} · {gap["projection_gcds"]} order gcds'
            if gap['square_tests']:
                count += f' · {gap["square_tests"]} reconstructed sum checked'
        if work.get('unvisited_half_entries'):
            count += f' · {compact_count(work["unvisited_half_entries"])} unbuilt entries'
    elif result['method'] == 'sum-signature':
        search = result['sum_signature']
        w = search['work']
        count = (f'{len(search["bases"])} modular bases · {w["local_sites"]:,} local residues tested · '
                 f'planned lists of {compact_count(w["left_entries"])} and {compact_count(w["right_entries"])}')
        if search['outcome'] == 'half_list_limit':
            count += f' · cap {search["max_half_entries"]:,} per list · stopped before construction'
        elif w['signature_matches'] is not None:
            count += (f' · {w["raw_interval_survivors"]:,} candidate sums · {w["signature_matches"]:,} matches'
                      f' · {w["modular_powers"]:,} modular powers · {w["square_tests"]:,} square tests')
            if 'incremental_work' in search:
                updated = search['incremental_work']
                count += (f' · reusing digit powers took {updated["modular_powers"]:,} powers, '
                          f'{updated["signature_multiplications"]:,} multiplications, '
                          f'{updated["signature_inversions"]:,} inversions')
            if w["halving_gcds"]:
                count += f' · {w["halving_gcds"]:,} gcds from the common exponent'
    elif result['method'] == 'carry-interval':
        w = result['carry_interval']
        ops = w['work']
        total = compact_count(int(w['low_candidates']))
        if w['covered']:
            scope = f'one interval covering {total} signed low corrections'
        else:
            scope = f'curvature bound failed · interval of {total} low corrections unresolved'
        count = (f'Radix 2<sup>{w["exponent"]}</sup> · high correction {w["high"]} · {scope} · '
                 f'{ops["geometry_sqrts"]} geometry square roots · {ops["convergent_steps"]} continued-fraction steps · '
                 f'{ops["trace_labels"]} auxiliary traces · {ops["square_tests"]} square tests · '
                 f'{ops["divisor_tests"]} divisor tests · {ops["gcd_tests"]} gcd tests')
        if w['hits']:
            count += ' · recovered low correction ' + ', '.join(escape(hit['low']) for hit in w['hits'])
    elif result['method'] == 'radix-carries':
        w = result['radix_carries']
        radices = f'{w["radices"]:,} dyadic radices'
        if "neighbor_checks" in w:
            radices = (f'{w["neighbor_checks"]:,} of {w["max_neighbor_checks"]:,} base remainders checked · '
                       f'{w["radices"]:,} bases dividing N−1 or N+1 tested')
        count = (f'{radices} · high correction ±{w["high_budget"]:,}, '
                 f'low correction ±{w["low_budget"]:,} · {w["candidates"]:,} candidates · '
                 f'{w["square_tests"]:,} square tests · {w["square_hits"]:,} exact squares')
        if w['hit'] is not None:
            hit = w['hit']
            base = str(hit["radix"]) if "radix" in hit else f'2<sup>{hit["exponent"]}</sup>'
            count += (f' · factor recovered at {base} '
                      f'with corrections ({hit["high"]}, {hit["low"]})')
    elif result['method'] == 'trace-transfer':
        w = result['trace_transfer']
        template, ops = w['template'], w['work']
        count = (f'Template setup {duration(w["setup_seconds"])} for {template["cells"]:,} ratio intervals'
                 f' · at most {template["universal_block_cap"]:,} blocks for products below '
                 f'2<sup>{w["template_bits"]}</sup> congruent to {w["residue"]} modulo 12'
                 f' · factor search {duration(w["search_seconds"])}'
                 f' · {ops["giants"]:,} blocks and {ops["babies"]:,} starting powers'
                 f' · {ops["labels_covered"]:,} candidate sums represented')
    elif result['method'] == 'trace-cover':
        w = result['trace_cover']
        count = (f'{w["catalogue"]:,} weight pairs · minimum {w["optimum"]:,} blocks · '
                 f'{compact_count(int(w["block"]))} starting powers in the priced table · '
                 f'{w["probes"]:,} weighted test ratios · '
                 f'{"public plan replay" if w.get("replayed_plan") else "planning"} {duration(w["plan_seconds"])}')
        if 'gap_three_blocks' in w:
            count += f' · earlier restricted planner {w["gap_three_blocks"]:,} blocks'
        if w['executed']:
            count += f' · factor search {duration(w["search_seconds"])}'
        else:
            count += ' · planned schedule only'
    elif result['method'] in ('weighted-stride', 'weighted-sparse'):
        w = result['weighted_stride']
        counts = w['work']
        scope = 'all windows generated' if w['schedule_complete'] else (w['limit'] or w['outcome']).replace('_',' ')
        count = (f'Weighted sums · {counts["babies"]:,} starting powers · {counts["giants"]:,} blocks'
                 f' · {counts["labels_covered"]:,} candidate sums · {escape(scope)}'
                 f' · search {duration(result["discovery_seconds"])}')
        if result['method'] == 'weighted-sparse':
            count += (f' · {counts["evaluations"]:,} positions evaluated'
                      f' · {counts["retained_evaluations"]:,} retained in the gcd test')
    elif result['method'] == 'factorial-progressions':
        w = result['factorial_progressions']
        counts = w['work']
        covered = counts.get('batched_candidates', 0) + counts.get('edge_candidates', 0)
        count = (f'Block products · {int(w["span"]):,} integers in budgeted interval'
                 f' · {covered:,} candidates covered · {counts.get("convolutions", 0)} convolutions'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'extension-trace':
        w = result['extension_trace']
        count = (f'Quadratic-extension sum · {position_budget(w["positions"], w["required_positions"])}'
                 f' · {w["selector_tests"]:,} selector checks · {escape(w["outcome"])}')
    elif result['method'] == 'reciprocal-wheel':
        w = result['reciprocal_wheel']
        count = (f'Paired factor intervals · {w["blocks"]:,} blocks tested'
                 f' · {w["compatible_candidates"]:,} of {w["ordinary_candidates"]:,} candidates retained'
                 f' · {w["evaluations"]:,} polynomial evaluations')
    elif result['method'] == 'local-midpoints':
        w = result['local_midpoints']
        count = (f'Prime-power midpoint tests · {w["range_queries"]} interval counts · '
                 f'{w["square_tests"]} integer square tests')
        if 'survivors' in w:
            count += f' · {int(w["survivors"]):,} possible midpoints remain'
    elif result['method'] == 'quartic-trace':
        w = result['quartic_trace']
        count = (f'Quartic character sums · {w["bits"]+2} bits per residue'
                 f' · {position_budget(w["positions"], w["required_positions"])}'
                 f' · {w["symbol_evaluations"]:,} symbol evaluations')
        if w['vector'] is not None:
            x, y = w['vector']
            count += f' · recovered coordinates ({x}, {y})'
    elif result['method'] == 'norm-band-product':
        w = result['norm_band_product']
        count = (f'Side {int(w["side"]):,} of {int(w["target_side"]):,}'
                 f' · {w["allowed_pairs"]:,} pairs inside the factor interval'
                 f' · {w["evaluations"]:,} polynomial evaluations · one gcd')
        if w.get('canonical'):
            count += ' · unique normalized representation'
    elif result['method'] == 'short-norm-boxes':
        w = result['short_norm_boxes']
        count = (f'Odd-coordinate norm grid · side {int(w["side"]):,} of {int(w["target_side"]):,}'
                 f' · polynomial degree {w["degree"]:,}'
                 f' · {w["evaluations"]:,} of {w["planned_evaluations"]:,} evaluations'
                 f' · {w["pair_values_covered"]:,} coordinate pairs across forms'
                 f' · {w["batch_gcds"]:,} batch gcds')
        if w['row_gcds'] or w['leaf_gcds']:
            count += f' · {w["row_gcds"]:,} row gcds · {w["leaf_gcds"]:,} individual gcds'
    elif result['method'] == 'universal-norms':
        w = result['universal_norms']
        count = f'Norm grid · side {int(w["side"]):,} of {int(w["target_side"]):,}'
        if w['mode'] == 'separating':
            count += f' · {w["selector_tests"]:,} coefficient checks'
            if w['selector'] is not None:
                count += f' · coefficient {w["selector"]:,}'
        else:
            count += f' · {w["forms_tested"]} forms searched · {w["empty_forms"]} excluded by size'
        count += (f' · {w["evaluations"]:,} polynomial evaluations'
                  f' · {w["pair_values_covered"]:,} coordinate pairs across forms'
                  f' · {w["batch_gcds"]:,} batch gcds')
        if w.get('row_gcds') or w.get('leaf_gcds'):
            count += f' · {w["row_gcds"]:,} row gcds · {w["leaf_gcds"]:,} individual gcds'
        if w.get('whole_modulus_batches'):
            count += f' · {w["whole_modulus_batches"]} whole-modulus batch gcds'
    elif result['method'] == 'norm-curves':
        w = result['norm_curves']
        if w['mode'] == 'residues':
            count = (f'Degree {w["degree"]} · {w["blocks"]:,} of {w["max_blocks"]:,} residue classes'
                     f' · {w["auxiliary_equations"]:,} auxiliary equations')
        else:
            count = (f'Degree 2 · {w["blocks"]:,} of {w["max_blocks"]:,} sectors'
                     f' · {w["resultants"]:,} quartics solved')
            if w['reuse_basis']:
                count += f' · {w["reused_bases"]:,} bases reused'
        count += (f' · {w["lll_calls"]:,} lattice reductions · {w["lll_swaps"]:,} swaps'
                  f' · {w["integer_root_nodes"]:,} root-isolation intervals'
                  f' · {w["representations"]:,} representations found')
    elif result['method'] == 'norm-directions':
        w = result['norm_directions']
        count = (f'{w["blocks"]:,} of {w["max_blocks"]:,} ellipse blocks'
                 f' · {w["line_tests"]:,} candidate lines'
                 f' · {w["discriminant_roots"]:,} square-root tests'
                 f' · {w["representations"]:,} representations found')
    elif result['method'] == 'polynomial-packets':
        w = result['polynomial_packet']
        coverage = 'complete height interval' if w['interval_complete'] else 'partial height interval'
        count = (f'All square-root classes at a {int(w["coefficient"]).bit_length():,}-bit coefficient'
                 f' · {w["euclidean_steps"]:,} Euclidean steps'
                 f' · {w["tested_lifts"]:,} of {int(w["possible_lifts"]):,} candidate quadratics checked'
                 f' · small values found {len(w["rows"]):,}'
                 f' · {coverage} · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'interior-prime-family':
        w = result['interior_prime_family']
        labels = 'residues 1 and 5 modulo 6' if 'blocks' in w else 'odd labels'
        count = (f'Multiplier six · {w["tests"]:,} square tests, budget {w["budget"]:,}'
                 f' · {labels} · {w["squares"]:,} square discriminants')
    elif result['method'] == 'residue-batch-allocation':
        w = result['residue_batch']
        left, right = w['weighted_tests']
        fixed = 'split' if w['fixed_found'] else 'unresolved'
        adaptive = 'split' if w['adaptive_found'] else 'unresolved'
        count = (f'{w["roots_per_schedule"]} square roots per search · remainder {w["residue"]} modulo 24'
                 f' · fixed 7 + 8 {fixed} · selected {left} + {right} {adaptive}')
        if 'fixed_certificate' in w:
            url = escape(w['fixed_certificate'], quote=True)
            evidence += f' · <a href="{url}">Checked factors from the fixed allocation</a>'
    elif result['method'] == 'two-interior-batches':
        w = result['two_interior_batches']
        names = ('ordinary', 'multiplier 6', 'multipliers 6 and 35')
        outcomes = [f'{name} {"split" if found else "unresolved"}'
                    for name,found in zip(names,w['found'])]
        count = f'{w["roots_per_schedule"]} square roots per search · ' + ' · '.join(outcomes)
    elif result['method'] == 'equal-six-budget':
        w = result['equal_six_budget']
        odd = 'split' if w['odd_found'] else 'unresolved'
        unit = 'split' if w['unit_found'] else 'unresolved'
        count = (f'{w["budget"]:,} square tests available per search'
                 f' · odd labels {odd} after {w["odd_tests"]:,}'
                 f' · residues 1 and 5 modulo 6 {unit} after {w["unit_tests"]:,}')
    elif result['method'] == 'primitive-multiplier':
        schedules = result['primitive_multiplier']['schedules']
        raw, wheel = schedules['raw'], schedules['wheel-prefix']
        count = (f'Consecutive labels used {raw["reduced"]["square_tests"]:,} of '
                 f'{raw["full"]["square_tests"]:,} square tests'
                 f' · mod-24 labels used {wheel["reduced"]["square_tests"]:,} of '
                 f'{wheel["full"]["square_tests"]:,} square tests')
    elif result['method'] == 'cheap-multiplier-selection':
        w = result['cheap_multiplier_selection']
        count = (f'Multiplier {w["k"]:,} chosen in {w["comparisons"]:,} comparisons'
                 f' · {w["trace_tests"]:,} discriminants tested'
                 f' · {w["total_roots"]:,} total integer square roots'
                 f' · {len(w["ordinary_factors"]):,} ordinary splits at the same root budget')
    elif result['method'] == 'shared-multiplier-prefix':
        w = result['shared_multiplier_prefix']
        count = (f'{w["trace_tests"]:,} square tests shared by {w["directions"]:,} weight pairs'
                 f' · {w["interval_count"]:,} disjoint intervals'
                 f' · {compact_count(int(w["positions"]))} candidate positions examined'
                 f' · {compact_count(int(w["unresolved_positions"]))} outside the intervals')
    elif result['method'] == 'weighted-trace-reuse':
        w = result['weighted_trace_reuse']
        count = (f'{escape(w["mode"])} · {w["work"]["setups"]:,} equations'
                 f' · {w["work"]["boundary_roots"]:,} endpoint roots'
                 f' · {w["work"]["discriminant_roots"]:,} discriminant roots'
                 f' · {compact_count(w["remaining_prefix_to_upper"])} positions beyond the examined prefix')
    elif result['method'] == 'reciprocal-sum-slice':
        w = result['reciprocal_sum_slice']
        count = (f'{w["product_terms"]:,} of {w["ordinary_candidates"]:,} odd wheel candidates multiplied'
                 f' · {w["sum_lookups"]:,} sum lookups'
                 f' · {w["fermat_square_roots"]:,} integer square roots in the comparison'
                 f' · {compact_count(int(w["untested_blocks"]))} slice blocks untested')
    elif result['method'] == 'reciprocal-sum-lanes':
        w = result['reciprocal_sum_lanes']
        ops = w['work']
        count = (f'{ops["product_terms"]:,} of {ops["ordinary_lower_terms"]:,} divisor candidates multiplied'
                 f' · {ops["lane_pricings"]:,} progressions checked'
                 f' · {ops["endpoint_quotients"]:,} endpoint divisions'
                 f' · {ops["guarded_blocks"]:,} blocks needed no progression checks'
                 f' · {compact_count(int(w["untested_blocks"]))} blocks untested')
    elif result['method'] == 'separating-period':
        w = result['separating_period']
        count = f'{w["mode"].capitalize()} mask · {escape(w["outcome"].replace("_", " "))}'
        if w['period'] is not None:
            link = escape(result['separating_period_proof']['proof'])
            count += (f' · <a href="{link}">least period {w["period"]}</a>'
                      f' · {w["residues_per_period"]} residues'
                      f' · {compact_count(int(w["visited"]))} of {compact_count(int(w["candidates"]))} positions'
                      f' · planned work {compact_count(int(w["planned_block_work"]))} · budget {w["max_work"]:,}')
    elif result['method'] == 'character-column':
        w = result['character_column']
        count = f'{w["mode"].capitalize()} interval · {escape(w["outcome"].replace("_", " "))}'
        if w['sign'] is not None:
            count += (f' · selector {w["d"]} · sign {w["sign"]}'
                      f' · {compact_count(int(w["visited"]))} of {compact_count(int(w["candidates"]))} positions'
                      f' · planned arithmetic cost {compact_count(int(w["planned_block_work"]))}'
                      f' · budget {w["max_work"]:,}')
    elif result['method'] == 'power-chain':
        w = result['power_chain']
        label = 'Powers of two' if w['mode'] == 'powers-of-two' else 'Divisors of the product minus one'
        count = f'{label} · {w["initial_powers"]} initial modular powers · {w["squarings"]:,} squarings · {w["gcd_calls"]} gcds'
        if w['first_whole'] is not None:
            count += f' · first residue equal to one at index {w["first_whole"]}'
        if 'power_chain_proof' in result:
            receipt = result['power_chain_proof']
            link = escape(receipt['proof'], quote=True)
            evidence += f'<p><a href="{link}">Download the power-chain proof</a></p>'
            if not checked:
                verification = duration(receipt['verification_seconds']) + ' (power-chain proof)'
    elif result['method'] == 'adaptive-quartic':
        w = result['adaptive_quartic']
        count = f'{w["jacobi_tests"]} sign tests · {w["gcd_calls"]} gcds'
        if w['selected_width'] is not None:
            count += f' · selected width {w["selected_width"]}'
        if w['successful_checks']:
            checks = ', '.join(escape(label.replace('_', ' ')) for label in w['successful_checks'])
            count += f' · factor found by {checks}'
    elif result['method'] == 'block-subresultant':
        w = result['block_subresultant']
        count = f'{w["rectangle_positions"]} consecutive candidates · block gcd {w["rectangle_gcd"]}'
        if w['pivot_gcds']:
            count += f' · polynomial gcd {w["pivot_gcd"]} · adjacent gcd {w["adjacent_gcd"]}'
    elif result['method'] == 'block-exclusion':
        block = result['block_exclusion']
        count = (f'{block["count"]} blocks of {block["side"]} consecutive integers · '
                 f'{block["positions"]:,} candidate positions')
        if block['outcome'] == 'certified':
            count += f' · {block["witness_coefficients"]:,} coefficients in the exclusion proof'
        else:
            count += f' · {block["work"]["candidate_gcds"]:,} individual gcds to locate a collision'
    elif result['method'] == 'growing-factorial':
        w = result['growing_factorial']
        operations = w['work']
        cap = '' if w['max_span'] is None else f" · cap {w['max_span']:,}"
        grid = ' on the final grid' if w['final_grid'] else ''
        count = (f"{w['mode'].capitalize()} growth{grid} · {compact_count(int(w['covered_span']))} of "
                 f"{compact_count(int(w['full_span']))} integers covered{cap}"
                 f" · {operations.get('checkpoint_gcds', 0):,} checkpoint gcds"
                 f" · {operations.get('peak_samples', 0):,} peak samples"
                 f" · {operations.get('convolution_input_coefficients', 0):,} convolution input coefficients")
        if w.get('max_inputs') is not None:
            count += f" · coefficient budget {w['max_inputs']:,}"
            if 'next_convolution_inputs' in operations:
                count += f" · next convolution requires {operations['next_convolution_inputs']:,} inputs"
        if w.get('checked_factor_range'):
            evidence += '<p>The factor certificate also checks the public interval and the reported range containing the factor.</p>'
    elif result['method'] == 'endpoint-offset-product':
        w = result['endpoint_offset']
        count = (f"{w['predicted_products']} predicted offset product · {w['search_roots']} search square root"
                 f" · stride {w['stride']} · {w['leading_ones']} leading one bits")
        if 'ordinary' in w:
            ordinary = w['ordinary']
            trace_distance = int(ordinary['trace_distance'])
            distance = (f"The factor sum lies {trace_distance:,} integer traces above the ordinary start.")
            if ordinary['midpoint_distance'] is not None:
                midpoint_distance = int(ordinary['midpoint_distance'])
                distance += f" Ordinary Fermat would advance {midpoint_distance:,} midpoints before its hit."
            evidence += f"<p>{distance} This comparison uses {ordinary['roots']} separate square root.</p>"
        receipt = result['endpoint_offset_receipt']
        link = escape(receipt['proof'], quote=True)
        evidence += f'<p><a href="{link}">Check the public offset prediction and probe result in Lean</a></p>'
        verification = ((verification + ' + ') if checked else '') + duration(receipt['seconds']) + ' (offset probe)'
    elif result['method'] == 'endpoint-pruning':
        w = result['endpoint_pruning']
        count = (f"{w['roots_per_schedule']} search roots · {sum(w['weighted_kept'])} weighted tests kept"
                 f" · {w['ordinary_extra']} tests reassigned to ordinary Fermat")
        previous = 'found a factor' if w['old_found'] else 'missed'
        ordinary = 'found a factor' if w['ordinary_found'] else 'missed'
        evidence += (f"<p>Comparison replay used {w['diagnostic_roots']} separate roots. "
                     f"The previous weighted search {previous}. Ordinary Fermat {ordinary}.</p>")
        if 'endpoint_pruning_receipt' in result:
            receipt = result['endpoint_pruning_receipt']
            link = escape(receipt['proof'], quote=True)
            evidence += (f'<p><a href="{link}">Check all 31 previous misses and the square at ordinary '
                         f'label {receipt["ordinary_ordinal"]}</a></p>')
            verification += ' + ' + duration(receipt['seconds']) + ' (trace comparison)'
    elif result['method'] == 'geometry-weight-menu':
        work = result['geometry_weight_menu']
        arms = ', '.join(f'({a}, {b}) for {h} tests' for a, b, h in work['selected_arms'])
        count = (f"Product remainder {work['residue']} modulo 24 · {arms}"
                 f" · {work['roots_per_schedule']} square roots per schedule")
        if work.get('previous_certificate'):
            link = escape(work['previous_certificate'])
            factors_before = ' × '.join(map(escape, work['previous_factors']))
            evidence += f'<p>Previous schedule found {factors_before}. <a href="{link}">Check the prime factors</a></p>'
    elif result['method'] == 'weighted-crowding':
        work = result['weighted_crowding']
        count = (f"{work['tests']:,} of {work.get('available_tests', 2016):,} weight pairs · {work['integer_roots']:,} square roots"
                 f" · {work['square_hits']} exact squares")
        if work['weights']:
            a, b = work['weights']
            count += f" · first success at weights {a}, {b}"
        if 'ordinary' in work:
            ordinary = work['ordinary']
            outcome = escape(ordinary['found']) if ordinary['found'] else "no factor"
            count += f" · ordinary Fermat found {outcome} in {ordinary['integer_roots']:,} square roots"
    elif result['method'] == 'blum-signed-powers':
        w = result['blum_signed_powers']
        signed, ordinary = w['signed'], w['ordinary']
        count = (f"Base {w['base']} · cap {w['budget']} · one initial power per method"
                 f" · signed {signed['squarings']} squarings, {signed['gcds']} gcds"
                 f" · ordinary {ordinary['squarings']} squarings, {ordinary['gcds']} gcds")
    elif result['method'] == 'power-ratio-remainder':
        w = result['power_ratio_remainder']
        bits = w['factor_bits']
        count = (f"Public exponent {int(w['exponent']):,} · {bits:,}-bit factors"
                 f" · deficit from 2<sup>{bits}</sup> inclusive to 2<sup>{bits+1}</sup> exclusive"
                 f" · product remainder {int(w['remainder']):,} · {w['convergents']:,} convergents"
                 f" · {w['width_survivors']:,} width-compatible candidates · {w['square_tests']:,} square tests")
        if not w['passed']:
            count += " · ruled out by the public remainder"
        if w['witness']:
            hit = w['witness']
            count += (f" · convergent {hit['index']} was {escape(hit['numerator'])}/{escape(hit['denominator'])}")
    elif result['method'] == 'square-anchor-slopes':
        work = result['square_anchor_slopes']['counts']
        count = (f"{work['slopes_visited']:,} fractions · {work['divisibility_tests']:,} divisibility tests"
                 f" · {work['discriminant_roots']:,} candidate square roots"
                 f" · {work['setup_roots']:,} setup square root")
    elif result['method'] == 'shifted-sum-divisors':
        run = result['shifted_sum_divisors']
        cost = run['work']
        count = (f"{cost['shifts']} neighbors · {cost['division_checks']:,} small-prime checks"
                 f" · {cost['cofactor_divisions']:,} cofactor divisions"
                 f" · {cost['divisors_proposed']:,} divisors proposed"
                 f" · {cost['candidate_roots']} candidate square roots and {cost['setup_roots']} setup root")
        if run['first_later']:
            hit = run['first_later']
            count += f" · shift {hit['shift']}, fraction {int(hit['numerator'])}/{int(hit['denominator'])}"
    elif result['method'] == 'intermediate-totient-rows':
        w = result['intermediate_totient_rows']
        cost = w['counts']
        count = (f"{cost['exponents']:,} guesses · {cost['visited_blocks']:,} Euclidean steps"
                 f" · {cost.get('endpoint_divisions', 0):,} endpoint divisions"
                 f" · {cost.get('width_indices', 0):,} candidate fractions"
                 f" · {cost.get('discriminant_roots', 0):,} candidate square roots"
                 f" · setup {cost['band_setup_roots']} square root and {cost['band_setup_divisions']} divisions")
    elif result['method'] == 'scaled-power-menu':
        w = result['scaled_power_menu']
        menu, cf, modular, fermat = w['menu'], w['cf'], w['modular'], w['fermat']
        fermat_outcome = 'split' if fermat['pair'] else 'no factor'
        count = (f"{menu['eligible']:,} distinct prefix LCMs · {cf['remainder_passes']:,} passed the remainder test"
                 f" · {cf['convergents']:,} continued-fraction steps · {cf['early_stops']:,} early stops"
                 f" · {cf['width_survivors']:,} width-compatible candidates · {cf['square_tests']:,} discriminant square roots"
                 f" · base-two comparison used {menu['power_updates']:,} modular power updates and"
                 f" {menu['eligible']:,} gcds ({modular['proper_gcd']:,} proper)"
                 f" · Fermat used {fermat['steps']:,} midpoint tests ({fermat_outcome})")
        if cf['first']:
            count += f" · first successful prefix through {cf['first']['prefix_index']:,}"
    elif result['method'] == 'local-gap-polynomial':
        w = result['local_gap_polynomial']
        count = (f"Multipliers through {w['multiplier_limit']:,} · up to {w['per_row']:,} positions per row"
                 f" · {w['coordinates']:,} candidate positions · {w['right_powers']:,} signed gap powers"
                 f" · {w['column_gcds']:,} polynomial gcds · {w['derivative_queries']:,} derivative readouts")
        if w['skipped_coordinates'] != '0':
            count += f" · {compact_count(int(w['skipped_coordinates']))} positions skipped below the multiplier cap"
    elif result['method'] == 'weighted-global-trace':
        w = result['weighted_global_trace']
        common = w['common']
        trace = w['global']
        count = (f"{common['assignments']:,} weight assignments · {common['gap_entries']:,} weight gaps"
                 f" · {common['coordinate_visits']:,} candidate positions"
                 f" · {trace['different_gap_hits']:,} matches across different gaps")
        if common['omitted_coordinates_below_limit'] != '0':
            count += f" · {compact_count(int(common['omitted_coordinates_below_limit']))} positions skipped inside the tested multiplier range"
    elif result['method'] == 'rectangular-root-windows':
        w = result['rectangular_windows']
        count = (f"{w['rows']:,} multipliers visited · {w['intervals']:,} intervals opened"
                 f" · {w['coordinates']:,} coordinates · {w['square_tests']:,} exact square tests")
        if w['first']:
            count += f" · first factor at multiplier {w['first']['multiplier']:,}"
        if 'bound' in w:
            bound = w['bound']
            kept = int(bound['allowed_at_most'])
            total = int(bound['rows'])
            removed = 10000*(total-kept)//total
            evidence += (f"<p>The known prime widths exclude at least {removed/100:.2f}% of all "
                         f"{compact_count(total)} multipliers. The complete retained intervals contain at most "
                         f"{compact_count(int(bound['coordinates_at_most']))} candidate positions. "
                         f'<a href="{escape(w["proof"])}">Checked counting proof</a></p>')
            count_time = duration(w['count_seconds']) + ' (counting proof)'
            verification = verification + ' + ' + count_time if checked else count_time
        if w['per_row'] is not None:
            count += f" · at most {w['per_row']} positions per interval through multiplier {w['rows_limit']:,}"
    elif result['method'] == 'tangent-lattice-arcs':
        w = result['tangent_lattice']
        if w['mode'] == 'count':
            count = (f"Complete tangent search ≤ {compact_count(int(w['tangent_block_upper']))} blocks "
                     f"({w['upper_ppm']/10000:.4f}% of the ordinary count) · 0 blocks searched")
            evidence += (f'<p>Lean checked the public chart dimensions, class counts, and block bounds. '
                         f'<a href="{escape(w["proof"])}">Download the counting proof</a></p>')
            verification = duration(w['verification_seconds']) + ' (counting proof)'
        else:
            count = (f"Two split primes per chart · {w['classes']:,} lattices · {w['blocks']:,} blocks "
                     f"· {w['line_tests']:,} lines · {w['points']:,} solutions")
    elif result['method'] == 'signed-norm-arcs':
        w = result['signed_norm_arcs']
        count = (f"{w['blocks']:,} of {compact_count(int(w['total_blocks']))} blocks"
                 f" · {w['line_tests']:,} lines tested · {w['points']:,} solutions found")
        if len(w['witnesses']) == 2:
            _, _, x, y = w['witnesses'][0]
            _, _, z, v = w['witnesses'][1]
            evidence += (f'<p>The points ({x:,}, {y:,}) and ({z:,}, {v:,}) gave a prime using '
                         f'the gcd of |{x:,} × {v:,} − {z:,} × {y:,}| and the input.</p>')
    elif result['method'] == 'three-root-targets':
        w = result['three_root_targets']
        targets = ', '.join(str(d) for d in w['targets'])
        count = (f"Targets {targets} · {w['steps']:,} of {w['budget']:,} continued-fraction steps"
                 f" · {w['walks']:,} expansions · {w['square_tests']:,} remainder square tests"
                 f" · {len(w['roots'])} targets with a root")
        hit = w['hit']
        if hit and hit['kind'] == 'three roots':
            evidence += ('<p>The three roots were multiplied modulo the input, then divided by the integer '
                         'square root of the product of the three targets. The result squared to 1. '
                         'Subtracting 1 and taking the gcd with the input gave the divisor.</p>')
        elif hit and hit['kind'] == 'two roots':
            evidence += f"<p>The gcd of the input and the difference between two roots of {hit['target']} yielded the divisor.</p>"
        elif hit:
            evidence += f"<p>The search found the divisor by a {escape(hit['kind'])}.</p>"
    elif result['method'] == 'target-norm-multiplier':
        w = result['target_norm']
        count = (f"Square-root target {w['target']} · skipped {w['skipped_multipliers']} of "
                 f"{w['eligible_multipliers']} eligible multipliers · {w['steps']:,} continued-fraction steps")
    elif result['method'] == 'projected-divisor-wheel':
        w = result['projected_wheel']
        count = (f"{w['steps']} continued-fraction steps · {w['projected_rank']} independent signs"
                 f" · {w['allowed_rows']:,} of {w['unit_rows']:,} divisor classes"
                 f" · {w['divisions']:,} trial divisions")
    elif result['method'] == 'reciprocal-anchor':
        w = result['reciprocal_anchor']
        if 'period' in (w['anchor'] or {}):
            count = (f"{w['steps']:,} convergent steps · period of {int(w['anchor']['period']).bit_length()} bits"
                     f" · at most {compact_count(int(w['possible_sum_positions_at_most']))} possible sums"
                     f" among {compact_count(int(w['sum_positions']))} positions after the modulus-60 sieve"
                     f" · {w['examined']} positions examined · {w['square_tests']} exact square tests")
        else:
            count = "Continued-fraction setup"
        receipt = result.get('anchor_receipt')
        if receipt:
            evidence += f' · <a href="{escape(receipt["proof"])}">Checked square witnesses and period count</a>'
            verification += ' + ' + duration(receipt['seconds']) + ' (residue proof)'
    elif result['method'] == 'neighbor-factorial':
        w = result['neighbor_factorial']
        count = (f"{w['raw_terms']} consecutive offsets · {w['filtered_terms']} after the modulo-72 test"
                 f" · gcd {escape(w['filtered_gcd'])} · {w['trace_square_roots']} square roots in the comparison")
    elif result['method'] == 'signed-discriminant-menu':
        w = result['signed_discriminant_menu']
        runs = w['modes']
        count = (f"Up to {w['trial_cap']} trials per method · prime-power cutoff {w['smooth_bound']}")
        for key, title in [('menu', 'Paired discriminants'), ('primes', 'Ascending primes'),
                           ('anchored_primes', 'Anchor then primes'), ('ordinary_projected', 'Projected units'),
                           ('ordinary', 'Ordinary units')]:
            r = runs[key]
            outcome = escape(r['divisor']) if r['divisor'] else 'no factor'
            count += f" · {title} returned {outcome} ({r['powers']} powers, {duration(r['wall_s'])})"
        r = runs['menu']
        count += (f" · paired search made {r['jacobi_tests']} Jacobi tests, "
                  f"{r['setup_gcds']} setup gcds and {r['readout_gcds']} readout gcds")
        count += f" · total comparison time {duration(w['total_search_seconds'])}"
        if w['certified_method']:
            certified = {'menu': 'paired discriminants', 'primes': 'ascending primes',
                         'anchored_primes': 'anchor then primes', 'ordinary_projected': 'projected units',
                         'ordinary': 'ordinary units'}[w['certified_method']]
            count += f' · certificate supplied by {certified}'
        receipt = result.get('signed_discriminant_receipt')
        if receipt:
            evidence += f' · <a href="{escape(receipt["proof"])}">Checked signed power and factor gcd</a>'
            verification += ' + ' + duration(receipt['seconds']) + ' (signed power)'
    elif result['method'] == 'complementary-keys':
        w = result['complementary_keys']
        runs = w['runs']
        count = f"{w['draws']:,} draws per method · seed {w['seed']} · product remainder {w['public_remainder']} modulo 12"
        for key, title in [('folded', 'Complementary labels'), ('old', 'Original labels'),
                           ('target', 'Directed product'), ('euclid', 'Even and odd coefficients')]:
            if key in runs:
                r = runs[key]
                outcome = escape(r['divisor']) if r['divisor'] else 'no factor'
                count += f" · {title} returned {outcome} in {duration(r['seconds'])}"
        if 'target' in runs:
            r = runs['target']
            count += f" · {r['target_values']:,} directed evaluations and {r['target_gcds']} readout gcds"
        if 'euclid' in runs:
            r = runs['euclid']
            count += f" · {r['euclid_inversions']:,} leading-coefficient inversions and {r['coefficient_updates']:,} coefficient updates"
        if w.get('certified_method') == 'euclid':
            count += ' · factor certificate obtained from the Euclidean search'
        if runs['folded'].get('norm_gcds'):
            count += f" · {runs['folded']['norm_gcds']} norm gcds on shared complements"
        receipt = result.get('complement_receipt')
        if receipt:
            evidence += f' · <a href="{escape(receipt["proof"])}">Checked complement gcd</a>'
            verification += ' + ' + duration(receipt['seconds']) + ' (complement gcd)'
        exclusion = result.get('complement_no_match_receipt')
        if exclusion:
            evidence += (f' · <a href="{escape(exclusion["proof"])}">Lean checks the regularity tests, '
                         f'middle labels and all {exclusion["pairs"]:,} pairs</a>')
            elapsed = duration(exclusion['seconds']) + ' (sample exclusions)'
            verification = verification + ' + ' + elapsed if checked else elapsed
    elif result['method'] == 'twelve-residue-collision':
        work = result['twelve_residue']
        runs = work['runs']
        primary = runs['twelve']
        count = (f"{work['draws']:,} draws per method · seed {work['seed']} · twelve-residue search {duration(primary['seconds'])} · "
                 f"{primary['distinct_keys']:,} distinct twelve-residue keys · "
                 f"{primary['derivative_values']:,} derivative evaluations · "
                 f"{primary['inversions']:,} batch inversions · {primary['setup_gcds']:,} setup, {primary['row_gcds']:,} row, "
                 f"{primary['pair_gcds']:,} pair and {primary['orientation_gcds']:,} orientation gcds")
        if primary['regular'] is not None:
            count += f" · {primary['regular']:,} regular samples"
        if primary['source'] != 'none':
            count += f" · {escape(primary['source'])} witness " + ", ".join(map(escape, primary['witness']))
        receipt = result.get('twelve_residue_witness')
        if receipt:
            evidence += f' · <a href="{escape(receipt["proof"])}">Download checked gcd witness</a>'
        if 'orientation' in primary:
            count += f" · orientation {primary['orientation']} gave difference {escape(primary['signed_difference'])}"
        for mode, label in [('matched', 'Same regular samples'), ('raw', 'Raw samples'), ('power', 'Twelfth powers')]:
            run = runs[mode]
            gcds = sum(run[key] for key in ('setup_gcds', 'row_gcds', 'pair_gcds', 'orientation_gcds'))
            outcome = escape(run['divisor']) if run['divisor'] else 'no split'
            count += f" · {label} returned {outcome} ({gcds:,} gcds in {duration(run['seconds'])})"
    elif result['method'] == 'reciprocal-prefix-pairs':
        work = result['reciprocal_prefix_pairs']
        count = (f"{work['sweep_comparisons']:,} of {work['bracket_pairs']:,} interval pairs visited"
                 f" · {work['inspected_lanes']:,} residue classes checked modulo {work['modulus']}"
                 f" · {compact_count(int(work['eliminated']))} smaller-factor locations removed"
                 f" · {compact_count(int(work['remaining']))} locations remain")
    elif result['method'] == 'dyadic-factor-bands':
        work = result['dyadic_factor_bands']
        count = (f"{work['examined']:,} of {work['max_positions']:,} budgeted positions examined"
                 f" · {work['modular_multiplications']:,} modular multiplications")
        for row in work['rows']:
            if row['mask_gcd'] is None:
                slots = compact_count(int(row['positions']))
                count += f" · binary position {row['index']} unfinished ({slots} positions in the band)"
            else:
                reading = 'the input' if row['mask_gcd'] == result['n'] else escape(row['mask_gcd'])
                count += f" · binary position {row['index']} gave gcd {reading}"
        if 'dyadic_first_mask_receipt' in result:
            receipt = result['dyadic_first_mask_receipt']
            link = escape(receipt['proof'], quote=True)
            evidence += f'<p><a href="{link}">Check the exact first coefficient gcd in Lean</a></p>'
            verification = duration(receipt['seconds']) + ' (coefficient gcd)'
    elif result['method'] == 'dyadic-totative-masks':
        work = result['dyadic_totative_masks']
        rows = work['rows']
        count = (f"{len(rows):,} coefficient gcds evaluated · maximum allowed row {work['max_row']:,}")
        if rows:
            observations = ', '.join(f"row {row['row']} gave gcd {escape(row['gcd'])}" for row in rows)
            count += f" · {observations}"
        if work['stopped_before'] is not None:
            count += (f" · stopped before binary position {work['stopped_before']:,}"
                      f" · next row size has {work['next_row_bits']:,} bits")
        if work['contrasts_checked']:
            count += f" · {work['contrasts_checked']:,} coprimality-count contrasts checked"
    elif result['method'] == 'half-gauss':
        work = result['half_gauss']
        receipt = result['half_gauss_receipt']
        count = (f"{work['terms']:,} coprimality checks · {work['units']:,} modular multiplications"
                 f" · {compact_count(int(work['untested']))} positions untested")
        if work['readout_gcd'] is None:
            count += ' · half product unfinished'
        else:
            count += f" · completed residue {work['prefix_residue']} · readout gcd {work['readout_gcd']}"
        if work['first_divisor'] is not None:
            count += f" · first nonunit at {work['first_nonunit']} gave divisor {work['first_divisor']}"
        link = escape(receipt['proof'], quote=True)
        evidence += f'<p><a href="{link}">Check the computed prefix and spent budget in Lean</a></p>'
        verification += ' + ' + duration(receipt['seconds']) + ' (prefix arithmetic)'
    elif result['method'] == 'quotient-pascal':
        work = result['quotient_pascal']
        receipt = result['quotient_pascal_receipt']
        count = (f"{work['terms']:,} of {compact_count(int(work['available']))} odd candidates"
                 f" · budget {work['budget']:,} · gcd {escape(work['gcd'])}"
                 f" · {compact_count(int(work['untested']))} untested")
        evidence += f'<p><a href="{escape(receipt["proof"])}">Check the candidate count and gcd in Lean</a></p>'
        receipt_time = duration(receipt['seconds']) + ' (candidate calculation)'
        verification = verification + ' + ' + receipt_time if checked else receipt_time
    elif result['method'] == 'short-pascal':
        w = result['short_pascal']
        if w['mode'] == 'exact':
            count = (f"Row {compact_count(int(w['row']))} · column {compact_count(int(w['column']))}"
                     f" · {w['coefficients_evaluated']} entries evaluated")
            if w['coefficient_bits'] is not None:
                count += f" · {w['coefficient_bits']:,}-bit entry"
            if 'short_row_size' in result:
                size = result['short_row_size']
                link = escape(size['proof'])
                evidence += f'<p><a href="{link}">Check why this entry needs more than 2<sup>{size["exponent"]}</sup> bits</a></p>'
        elif w['mode'] == 'tree':
            count = (f"{w['checked_candidates']:,} of {compact_count(int(w['candidates']))} candidates"
                     f" · degree {w['work']['roots']:,} · {w['work']['points']:,} evaluations")
        else:
            count = (f"{compact_count(int(w['span']))} integers · wheel {w['wheel']}"
                     f" · {w['work'].get('blocks',0):,} blocks")
    elif result['method'] == 'hasse-hankel-probe':
        w = result['hasse_hankel_probe']
        count = (f"{w['shifts_checked']} shifts · {w['raw_gcds']} determinant gcds"
                 f" · {w['comparison_gcds']} comparison gcds")
        if w['first_shift'] is not None:
            count += f" · first factor at shift {escape(w['first_shift'])}, determinant {w['first_start'] + 1}"
    elif result['method'] == 'translated-hasse':
        count = hasse_summary(result['hasse'])
        if 'coefficient_proof' in result:
            link = escape(result['coefficient_proof']['proof'])
            evidence += f'<p><a href="{link}">Check the computed residues and gcds</a></p>'
    elif result['method'] == 'cubic-forced':
        w = result['cubic_forced']
        if w['mode'] == 'universal':
            count = (f'Rows 1 and 4 · {w["work"]["signed_divisor_tests"]} signed divisor tests'
                     f' · {len(w["complementary_traces"])} matching traces'
                     f' · {sum(w["root_nodes"])} quartic isolation intervals')
            if w.get('first_proper_gcd_source') == 'derivative':
                count += f' · ordinary gcds {w["ordinary_gcds"][0]} · derivative gcd {w["derivative_gcd"]}'
            if 'forced_nonsquare' in result:
                link = escape(result['forced_nonsquare']['proof'])
                evidence += f'<p><a href="{link}">Check why these rows give no cubic square</a></p>'
        elif w['mode'] == 'varied':
            count = (f'{w["parameter_pairs"]} parameter pairs · {w["work"]["representative_visits"]} shifts'
                     f' · {w["work"].get("signed_divisor_tests",0)} signed divisor tests'
                     f' · {len(w["trace_hits"])} matching traces')
            if w.get('first_proper_gcd_source'):
                count += f' · first proper gcd from the {escape(w["first_proper_gcd_source"])} test'
        else:
            label = 'One diagonal shape tested' if w['mode'] == 'diagonal' else 'One predicted midpoint tested'
            count = (f'{label} · {w["integer_cube_roots"]} integer cube root'
                     f' · {w["integer_square_roots"]} integer square root'
                     f'{"s" if w["integer_square_roots"] != 1 else ""}')
        if 'fermat_tests_to_displayed_pair' in w:
            count += f' · ordinary Fermat positions to these factors {compact_count(int(w["fermat_tests_to_displayed_pair"]))}'
    elif result['method'] == 'cubic-readout':
        w = result['cubic_readout']
        count = f'{w.get("tested", 0):,} combinations tested · {w.get("counts", {}).get("square", 0):,} unit square relations'
        if 'projected_relation' in result:
            i = w['first_rescue']['index']
            count += f' · combination {i} gave a factor only after changing the readout'
            evidence += f'<p><a href="{escape(result["projected_relation"])}">Check both original gcds and the projected factor</a></p>'
    elif result['method'] == 'cubic-smooth-bases':
        w = result['cubic_smooth_bases']['two_three']
        arm = w['adaptive']
        count = (f'{arm["work"]["certified_bases"]:,} smooth-base cubics · {arm["all_rows"]["visited"]:,} rows'
                 f' · {arm["all_rows"]["rational_smooth"]:,} smooth ordinary values'
                 f' · {arm["all_rows"]["joint"]:,} smooth on both sides'
                 f' · {w["matched_offsets"]["all_rows"]["joint"]:,} on both sides for matched conventional bases')
    elif result['method'] == 'cubic-trace':
        w = result['cubic_trace']
        limits = w['limits']
        count = (f'{w.get("candidate_rows", 0):,} primitive linear rows'
                 f' (|a| ≤ {limits["a_limit"]}, 1 ≤ b ≤ {limits["b_limit"]})'
                 f' · {w.get("smooth_rows", 0):,} rows smooth on both sides'
                 f' · {w["work"]["trial_prime_visits"]:,} trial-prime visits'
                 f' · up to {limits["trace_cap"]} dependencies per character filter')
        for arm in w['arms']:
            count += (f'<br>{arm["bits"]} character bits · {arm["tested"]} dependencies tested'
                      f' · {arm["true_squares"]} field squares · {arm["gcd_tests"]} gcds'
                      f' · {compact_count(int(arm["remaining_dependencies"]))} dependencies left')
        if 'cubic_relation' in result:
            relation = result['cubic_relation']
            evidence += (f'<p><a href="{escape(relation["proof"])}">Check the cubic square and both gcds</a>'
                         f' ({relation["row_count"]} selected rows)</p>')
    elif result['method'] == 'mixed-negative-template':
        w = result['mixed_negative_template']
        count = (f'Odd factor-sum candidates · {w["visited"]:,} tested · '
                 f'{compact_count(int(w["candidates_left"]))} later candidates')
    elif result['method'] == 'mixed-negative-norms':
        w = result['mixed_negative_norms']['work']
        count = (f'{w["label_gcds"]:,} label gcds · {w["square_tests"]:,} pairs tested · '
                 f'{w["unequal_matches"]:,} unequal square matches · {w["splits"]:,} splitting matches')
        if result.get('mixed_relation'):
            evidence += f'<p><a href="{escape(result["mixed_relation"])}">Download the two-remainder proof</a></p>'
    elif result['method'] == 'multiplier-polynomials':
        w = result['multiplier_polynomials']
        choice = 'Factor during selection' if w['multiplier'] is None else f'Multiplier {w["multiplier"]}'
        count = (f'{choice} · {w["positions"]:,} positions · '
                 f'{w.get("sieve_marks", 0):,} sieve marks · {w.get("prime_divisions", 0):,} divisions · '
                 f'{w.get("smooth_rows", 0):,} smooth rows · {w.get("dependencies", 0):,} square relations')
    elif result['method'] == 'polynomial-relations':
        w = result['polynomial_relations']
        modes = {'single': 'Single interval', 'square': 'Square coefficients', 'edges': 'Shared prime coefficients'}
        count = (f'{modes[w["mode"]]} · {w["positions"]:,} positions · {w["sieve_marks"]:,} sieve marks · '
                 f'{w["smooth_rows"]:,} smooth rows · {w.get("dependencies", 0):,} square relations · '
                 f'{w.get("gcd_tests", 0):,} gcd tests')
        if w['policy'] == 'coefficient':
            count += ' · even row count at each coefficient'
    elif result['method'] == 'seed-gap-sieve':
        w = result['seed_gap_sieve']
        count = (f'Fraction norm at most {w["max_norm"]:,} · wheel modulus {w["modulus"]:,} · '
                 f'{w["entries"]:,} square classes · gap count {w["gaps"]:,} · '
                 f'{w["square_tests"]:,} candidate square roots computed')
    elif result['method'] == 'guided-pairs':
        w = result['guided_pairs']
        count = (f'Fraction norm at most {w["max_norm"]:,} · '
                 f'{w["multipliers"]:,} of {w["max_multipliers"]:,} multiplier roots computed · '
                 f'{w["square_tests"]:,} eligible gaps tested for a square')
    elif result['method'] == 'same-source-pairs':
        w = result['same_source_pairs']
        source = {'unit': 'unit residues', 'square': 'squares of units'}[w['mode']]
        count = (f'Fraction pairs from {source} · {w["draws"]:,} of {w["max_draws"]:,} draws · '
                 f'{w["short_fractions"]:,} short fractions · '
                 f'{w["exact_pair_tests"]:,} of {w["possible_pairs"]:,} possible pairs checked exactly')
    elif result['method'] == 'fraction-chains':
        w = result['fraction_chains']
        count = (f'Euclidean fractions · {w["draws"]:,} of {w["max_draws"]:,} draws · '
                 f'{w["candidates"]:,} fractions tested · {w["accepted_draws"]:,} draws with smooth fractions · '
                 f'{w["smooth_rows"]:,} smooth rows')
    elif result['method'] == 'rational-squares':
        w = result['rational_squares']
        count = (f'{w["mode"].capitalize()} square search · {w["draws"]:,} of {w["max_draws"]:,} draws · '
                 f'{w["euclidean_divisions"]:,} Euclidean divisions · {w["smooth_rows"]:,} smooth rows · '
                 f'{w["tested"]:,} relations tested')
    elif result['method'] == 'scored-multipliers':
        w = result['scored_multipliers']
        count = (f'Continued fraction · multiplier {w["multiplier"]} · {w["candidates"]} choices considered · '
                 f'{w["residue_checks"]} small-prime residue checks · {w["sign_comparisons"]} sign comparisons · '
                 f'{w["steps"]:,} of {w["max_steps"]:,} steps · '
                 f'{w["tested"]:,} relations tested')
    elif result['method'] == 'crt-square-norms':
        w = result['crt_square_norms']
        count = (f'Square-root classes · {w["windows"]:,} of {w["total_windows"]:,} moduli opened · '
                 f'{w["left_size"]:,} left and {w["right_size"]:,} right partial sums in total · '
                 f'{w["visited_hits"]:,} of {w["interval_hits"]:,} window hits checked · '
                 f'{w["private_pruned"]:,} rows excluded · {w["tested"]:,} combined relations tested')
    elif result['method'] == 'partition-recurrence':
        w = result['partition_recurrence']
        count = (f'Sparse partition series · index limit {w["max_index"]:,} · '
                 f'{w["signed_updates"]:,} of {w["possible_updates"]:,} possible additions used')
    elif result['method'] == 'theta-residues':
        w = result['theta_residues']
        count = (f'Power-series coefficient · index limit {w["max_index"]:,} · '
                 f'{w["convolution_terms"]:,} convolution terms · {w["candidates_tested"]:,} candidate divisors')
    elif result['method'] == 'line-powers':
        w = result['line_powers']
        tally = w['work']
        names = {'square-1': 'Dickson polynomial at N² − 1', 'minus': 'Dickson polynomial at N − 1',
                 'plus': 'Dickson polynomial at N + 1', 'monomial-square-1': 'Ordinary power at N² − 1',
                 'monomial-triple-minus': 'Ordinary power at 3(N − 1)'}
        count = (f'{names[w["exponent"]]} · {tally["labels"]:,} of {w["max_seeds"]:,} labels · '
                 f'{tally["gcds"]:,} gcds · {tally["ladder_steps"]:,} recurrence steps · '
                 f'{tally["modular_powers"]:,} ordinary powers')
    elif result['method'] == 'pooled-relations':
        w = result['pooled_relations']
        count = (f'Continued fractions with multipliers {", ".join(map(str, w["multipliers"]))} · '
                 f'{w["steps"]:,} of {w["max_steps"]:,} steps · '
                 f'{w["distinct_rows"]:,} distinct results · {w["square_tests"]:,} individual square tests · '
                 f'{w["tested"]:,} combined relations tested')
    elif result['method'] == 'pell-relations':
        w = result['pell_relations']
        count = (f'Continued-fraction relations · {w["steps"]:,} of {w["max_steps"]:,} steps · '
                 f'{w["private_pruned"]:,} rows excluded · '
                 f'{w["tested"]:,} of {w["dependencies"]:,} independent combinations tested')
    elif result['method'] == 'four-square-lines':
        w = result['four_square_lines']
        count = (f'Four-square representations · {w["triples"]:,} of {w["max_triples"]:,} triples tested · '
                 f'{w["representations"]:,} representations · {w["finite_labels"]:,} slopes · '
                 f'{w["pair_gcds"]:,} pair comparisons')
    elif result['method'] == 'salie-blocks':
        w = result['salie_blocks']
        outcome = ('sum decoded' if w['outcome'] == 'decoded' else
                   'sum unfinished, factor found in scan' if w['scan_factor'] is not None else 'sum unfinished')
        count = (f'Blocked sum · {outcome} · {w["orbits"]:,} of {w["max_orbits"]:,} orbits · '
                 f'{w["trig_calls"]} trigonometric evaluations · {w["complex_products"]:,} complex products')
    elif result['method'] == 'folded-square':
        w = result['folded_square']
        count = (f'Fixed-frequency sum · {w["sums"]} complete sums · '
                 f'{w["terms"]:,} of {w["max_terms"]:,} unit terms · '
                 f'{w["unit_gcds"]:,} gcd tests')
    elif result['method'] == 'salie-seed':
        w = result['salie_seed']
        count = (f'Shared Salié reading · {w["sums"]} complete sums · '
                 f'{w["terms"]:,} of {w["max_terms"]:,} unit terms · '
                 f'{w["unit_gcds"]:,} gcd tests · {w["certified_cells"]} certified rounding decisions')
    elif result['method'] in ('divisor-samples', 'salie-residues'):
        w = result[result['method'].replace('-', '_')]
        outcome = {'phase_split': 'recovered a root', 'frequency_gcd': 'frequency gcd split',
                   'crt_split': 'reconstructed a root by CRT', 'prime_gcd': 'scheduled prime split',
                   'budget': 'term budget exhausted', 'size_limit': 'size limit reached',
                   'unresolved': 'unresolved'}[w['outcome']]
        count = (f'Salié sums · {outcome} · {w["sums"]:,} distinct sums · '
                 f'{w["terms"]:,} of {w["max_terms"]:,} terms · '
                 f'{w["unit_gcds"]:,} unit tests during setup')
        if result['method'] == 'salie-residues':
            count += f' · {w["prime_count"]} scheduled primes'
    elif result['method'] == 'wide-modulus':
        w = result['wide_modulus']
        order = w['order']
        count = (f'One-interval sieve · modulus {w["m"]:,} · '
                 f'{w["work"].get("baby_powers", 0):,} baby powers · '
                 f'{w["work"].get("giant_powers", 0):,} giant powers · '
                 f'{order["work"]["certificate_gcds"]:,} order checks · '
                 f'{order["work"]["progression_gcds"]:,} progression gcds · '
                 f'search {duration(result["discovery_seconds"])}')
        if not checked:
            count += ' · ' + escape(w['unresolved_stage'].replace('_', ' '))
    elif result['method'] == 'short-basis':
        w = result['short_basis']
        extra = 'on' if w['use_exceptional'] else 'off'
        count = (f'Short lattice weights · {w["sparse_entries"]:,} baby table entries'
                 f' · {w["kept"]:,} ordinary giant records · {w["ordinary_gcds"]:,} ordinary gcds'
                 f' · exceptional search {extra} · {w["exceptional_gcds"]:,} exceptional gcds'
                 f' · {w["fallback_gcds"]:,} fallback gcds · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'pascal':
        w = result['pascal']
        count = (f'Binomial formula · {escape(w["cutoff"])} cutoff · index {escape(w["index"])}'
                 f' · index budget {w["max_index"]:,} · coefficients evaluated {w["coefficients_evaluated"]}')
        if w['coefficient_bits'] is not None:
            count += f' · exact coefficient size {w["coefficient_bits"]:,} bits · residue {escape(w["residue"])}'
        count += f' · search {duration(result["discovery_seconds"])}'
    elif result['method'] == 'inverse-windows':
        w = result['inverse_windows']
        count = (f'Modular inverses · {w["entries"]:,} table entries · {w["geometric_cells"]:,} rectangle lookups'
                 f' · {w["modular_points"]:,} candidate products · {w["baseline_trial_odds"]:,} divisions in a full trial scan'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'midpoint-readings':
        w = result['readings']
        count = (f'Jacobi sign checks · {w["midpoints"]:,} initial midpoints'
                 f' · {w["evaluations"]:,} sign evaluations · {w["final_square_tests"]:,} final square tests'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'continued-square':
        w = result['continued_square']
        cap = f' · cap {w["max_convergents"]}' if w["max_convergents"] is not None else ''
        count = (f'Continued fractions of the square-root residual · {w["convergents"]} convergents'
                 f'{cap} · {w["square_tests"]} square tests after the initial integer square root'
                 f' · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'square-offset':
        w = result['square_offset']
        count = (f'Corrected totient square · {w["gaps_tested"]} of {w["max_gap"]} index gaps tested'
                 f' · {w["discriminants"]} discriminants · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'predecessor-square':
        w = result['predecessor_square']
        count = (f'Totient square classes · {w["scales_tested"]} scales tested'
                 f' · inclusive limit {w["max_scale"]} · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'gap-stride':
        w = result['gap_stride']
        count = (f'Powers of five in the half-gap · exponent {w["exponent"]} of {w["max_exponent"]}'
                 f' · {w["per_root"]} midpoints per root · {w["square_tests"]} square tests'
                 f' · {w["lift_tests"]} modular digit tests · search {duration(result["discovery_seconds"])}')
    elif result['method'] == 'shifted':
        outcome = 'split' if result['shifted']['status'] == 'split' else 'no split'
        count = f'Shifted-square formula · {outcome} · {result["fermat_steps"]} Fermat midpoints'
    elif result['method'] == 'shifted-square-sum-readout':
        w = result['shifted_square_sum_readout']
        count = (f'{w["root_lifts"]:,} binary root lifts at {w["precision"]:,}-bit precision'
                 f' · predicted sum {w["candidate_sum"]:,}'
                 f' · integer sum checks {w["integer_sum_checks"]:,}'
                 f' · discriminant {w["discriminant"]:,}')
    else:
        unit = 'midpoint' if result['fermat_steps'] == 1 else 'midpoints'
        count = f'Fermat pipeline · {result["fermat_steps"]} {unit} tested · budget {result["max_steps"]}'
    provenance = ''
    if measured := result.get('measurement'):
        working_tree = ' · local changes present' if measured.get('local_changes_at_start') else ''
        provenance = (f'<p>Measured {escape(measured["measured_at"])} on {escape(measured["cpu"])}'
                      f' · Python {escape(measured["python"])} · {revision_label(measured, repo)}{working_tree}</p>')
    receipt = result.get('certificate_verification')
    if receipt and receipt['reused']:
        working_tree = ' · local changes present' if receipt.get('local_changes_at_start') else ''
        provenance += (f'<p>Factorization certificate reused. Kernel checked '
                       f'{escape(receipt["measured_at"])} in {duration(receipt["kernel_seconds"])}'
                       f' · {revision_label(receipt, repo)}{working_tree}</p>')
    return f'''<details id="{name}"><summary><span class="case-title">{escape(result['description'])}</span>
<span class="numeric size">{size} bits</span><span class="{cls}">{status}</span>
<span class="numeric time">{duration(result['wall_seconds'])}</span></summary><div class="payload">
<p>{count}</p><p class="label">Input</p><code>{escape(result['n'])}</code>
<p class="label">{'Prime factors' if checked else 'Resolved portion'}</p><code>{factors}</code>
<p>Verification step {verification}</p>{provenance}<div>{evidence}</div></div></details>'''


FINDING_TYPES = {
    'gains': 'Search improvements',
    'cases': 'Special-case recoveries',
    'limits': 'Method limits',
    'formulas': 'Theoretical relations',
}

CARD_TYPES = {
    'gains': 'Search improvement',
    'cases': 'Special-case recovery',
    'limits': 'Method limit',
    'formulas': 'Theoretical relation',
}


def proof_library(out, tree, run_ids):
    findings = json.loads((ROOT / 'site/findings.json').read_text())
    counts = dict.fromkeys(FINDING_TYPES, 0)
    cards = []
    for finding in findings:
        category = finding['category']
        counts[category] += 1
        sources = []
        for source in finding['sources']:
            href = source['href']
            if href.startswith('#'):
                if href[1:] not in run_ids:
                    continue
            elif href.startswith('proofs/'):
                if not (out / href).is_file():
                    continue
            else:
                href = f'{tree}/{href}'
            sources.append(f'<li><a href="{escape(href, quote=True)}">{escape(source["label"])}</a></li>')
        card_id = 'finding-' + escape(finding['id'], quote=True)
        cards.append(f'''<article class="finding" id="{card_id}" data-finding data-category="{category}" aria-labelledby="{card_id}-title">
<div class="finding-heading"><span class="finding-type">{CARD_TYPES[category]}</span>
<h3 id="{card_id}-title"><a href="#{card_id}">{escape(finding['title'])}</a></h3></div>
<dl><div><dt>Impact</dt><dd>{escape(finding['impact'])}</dd></div><div><dt>Scope</dt><dd>{escape(finding['scope'])}</dd></div></dl>
<details class="evidence"><summary>Evidence and sources</summary>
<p>{escape(finding['detail'])}</p><ul class="source-list">{''.join(sources)}</ul></details></article>''')
    buttons = []
    for key, label in [('all', 'All'), *FINDING_TYPES.items()]:
        count = len(findings) if key == 'all' else counts[key]
        pressed = 'true' if key == 'all' else 'false'
        buttons.append(f'<button type="button" data-filter="{key}" aria-pressed="{pressed}">'
                       f'{label} <span class="filter-num">{count}</span></button>')
    return dict(finding_cards='\n'.join(cards), finding_filters='\n'.join(buttons))


def render(out):
    data = json.loads((out / 'results.json').read_text())
    results = sorted(data['results'], key=lambda row: -row['bits'])
    biggest = max((row for row in results if row['verified']), key=lambda row: row['bits'])
    repo = 'https://github.com/' + escape(data['repository'])
    sha = escape(data['commit'])
    complete = sum(row['verified'] for row in results)
    run_link = f' · <a href="{repo}/actions/runs/{escape(data["run_id"])}">Workflow run</a>' if data['run_id'] else ''
    if data.get('local_changes_at_start'):
        run_link += ' · local changes present at start'
    if data.get('commit_at_finish'):
        finish = escape(data['commit_at_finish'], quote=True)
        run_link += f' · checkout changed during measurement to <a href="{repo}/commit/{finish}">{finish[:7]}</a>'
    library = proof_library(out, f'{repo}/blob/{sha}', {row['id'] for row in results})
    reuse = data.get('benchmark_cache', {})
    if 'reused' in reuse:
        run_link += (f' · {int(reuse["executed"]):,} cases run · '
                     f'{int(reuse["reused"]):,} unchanged cases reused')
    if not any('measurement' in row for row in results):
        run_link += f' · Measured on {escape(data["cpu"])} · Python {escape(data["python"])}'
    html = Template((ROOT / 'site/index.html').read_text()).substitute(
        **library,
        repo=repo, tree=f'{repo}/blob/{sha}', commit_url=f'{repo}/commit/{sha}', sha=sha[:7],
        bits=f"{biggest['bits']:,}", largest_desc=escape(biggest['description']), largest_id=escape(biggest['id']),
        count=len(results), complete=complete, partial=len(results) - complete,
        rows='\n'.join(case_row(result, repo) for result in results), cpu=escape(data['cpu']), python=escape(data['python']),
        lean=escape(data['lean']), date=escape(data['measured_at']), run_link=run_link)
    (out / 'index.html').write_text(html)
    for asset in ('style.css', 'findings.js'):
        shutil.copyfile(ROOT / 'site' / asset, out / asset)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=ROOT / 'build' / 'site')
    render(parser.parse_args().out)
