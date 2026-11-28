"""Compare first-factor policies on independent, fixed equal-width prime pairs."""
import hashlib
import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

from experiments.quotient_strip_global_squares import lehman_first, scan as square_scan, targets
from experiments.quotient_strip_prime_sieve import scan as weighted_scan


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-width-holdout.json'
WIDTHS = (12, 15, 18, 21)
PAIRS_PER_WIDTH = 24
MATCHED = ('raw', 'disc_mod24', 'sum_mod24', 'sum_mod24_four_primes')
POLICIES = ('raw', 'sum_mod24_four_primes', 'weighted_exact24', 'weighted_four_primes', 'in_block')


def draw_prime(bits, pair, draw, side):
    """Reject composites using exact trial division on at most 21 bits."""
    for attempt in range(10000):
        seed = f'global-chord-holdout-v1:{bits}:{pair}:{draw}:{side}:{attempt}'
        h = int.from_bytes(hashlib.sha256(seed.encode('ascii')).digest(), 'big')
        n = 2**(bits-1) + 2*(h % 2**(bits-2)) + 1
        if all(n % d for d in range(3, isqrt(n)+1, 2)):
            return n
    raise ArithmeticError('Prime draw exceeded the reproducibility guard')


def cohort(bits):
    pairs = []
    for pair in range(PAIRS_PER_WIDTH):
        for draw in range(10000):
            p, q = sorted(draw_prime(bits, pair, draw, side) for side in ('p','q'))
            if p != q and (p*q).bit_length() == 2*bits and (p,q) not in pairs:
                pairs.append((p,q))
                break
        else:
            raise ArithmeticError('Product draw exceeded the reproducibility guard')
    return pairs


def search(n, policy, first_squares=None):
    if policy in ('weighted_four_primes', 'in_block'):
        hits, work, _ = weighted_scan(n, 'packed_images', stop=True,
                                      global_gcd=policy != 'in_block')
        if len(hits) != 1 or not 1 < hits[0] < n or n % hits[0]:
            raise ArithmeticError('Expected a proper divisor')
        pair = sorted((hits[0], n // hits[0]))
        return work['blocks'], work.get('square_roots', 0), pair, None
    _, first, squares, signals = square_scan(n, policy)
    if first is None:
        raise ArithmeticError('Missing first factor')
    if first_squares is not None:
        first_squares[policy] = first
    roots = first['work'].get('discriminant_square_roots', 0)
    return first['block'] + 1, roots, first['factors'], (squares, signals)


def primitive_row(n, multiplier, label, root):
    """Remove common content from the two coordinates of a verified square."""
    if (label-root) % 2 or root*root != label*label-4*multiplier*n:
        raise ArithmeticError('Invalid square signal')
    scale = gcd((label-root)//2, (label+root)//2)
    if multiplier % (scale*scale):
        raise ArithmeticError('Control lost product content on normalization')
    k, z, t = multiplier//(scale*scale), label//scale, root//scale
    if z*z-t*t != 4*k*n or not 1 < gcd(z-t, n) < n:
        raise ArithmeticError('Primitive square did not split the product')
    return dict(multiplier=k, label=z, root=t, scale=scale)


def outside_lehman(n, limit, row):
    """Check the real upper bound by cross multiplication, without endpoint rounding."""
    k, z = row['multiplier'], row['label']
    denominator = 8*k*(limit+1)
    excluded = []
    if k > limit:
        excluded.append('multiplier limit')
    if (z*denominator)**2 > 4*k*n*(denominator+1)**2:
        excluded.append('upper sum bound')
    if (z-k-1) % 2 or (k % 2 and (z-k-n) % 4):
        excluded.append('sum congruence')
    return excluded


def matched_first(n, chord_hits):
    root_calls = {}
    chord = chord_hits['raw']
    for method in MATCHED:
        if method not in chord_hits:
            search(n, method, chord_hits)
        first = chord_hits[method]
        limit, hit, work = lehman_first(n, method)
        if method == 'raw':
            lehman = hit
        if hit != lehman or first['factors'] != hit['factors'] or any(
                first[key] != chord[key] for key in ('block','weights','label','root')):
            raise ArithmeticError('Matched policies changed a split or its search position')
        root_calls[method] = [first['work']['discriminant_square_roots'], work['discriminant_square_roots']]

    u,v = chord['weights']
    original = primitive_row(n, u*v, chord['label'], chord['root'])
    reference = primitive_row(n, lehman['multiplier'], lehman['label'], lehman['root'])
    excluded = outside_lehman(n, limit, original)
    earlier = (original['multiplier'], original['label']) < (lehman['multiplier'], lehman['label'])
    if (earlier and not excluded) or outside_lehman(n, limit, lehman):
        raise ArithmeticError('First split contradicts ascending multiplier and sum order')
    if not limit**3 <= n < (limit+1)**3 or n > 2*hit['factors'][0]**2:
        raise ArithmeticError('Balanced-prime promise or cube-root bound failed')

    setup = Counter()
    for index, *_ in targets(n, setup):
        if index == chord['block']:
            break
    # Geometry and congruence setup is the same for all four Lehman screens.
    setup_keys = ('cube_root_power_comparisons', 'multipliers', 'endpoint_square_roots',
                  'endpoint_divisions', 'congruence_alignments')
    return dict(chord_primitive=original, lehman_primitive=reference, chord_weights=chord['weights'],
                multiplier_limit=limit, chord_exclusions=excluded, root_calls=root_calls,
                chord_setup=dict(setup), lehman_setup={key: work[key] for key in setup_keys})


def compared(chord, lehman):
    if chord == lehman:
        return 'tie'
    return 'chord_lower' if chord < lehman else 'lehman_lower'


def summarize_matches(records):
    roots = {name: Counter() for name in MATCHED}
    primitive = Counter()
    chord_setup, lehman_setup = Counter(), Counter()
    exclusions = Counter()
    for record in records:
        row = record['lehman_comparison']
        chord_setup.update(row['chord_setup'])
        lehman_setup.update(row['lehman_setup'])
        for name,(a,b) in row['root_calls'].items():
            roots[name].update(chord_roots=a, lehman_roots=b)
            roots[name][compared(a,b)] += 1
        chord, lehman = row['chord_primitive'], row['lehman_primitive']
        same = all(chord[key] == lehman[key] for key in ('multiplier', 'label', 'root'))
        primitive['same_row' if same else 'different_row'] += 1
        primitive[compared(chord['multiplier'],lehman['multiplier'])] += 1
        primitive['chord_scaled'] += int(chord['scale'] > 1)
        primitive['lehman_scaled'] += int(lehman['scale'] > 1)
        reason = ' and '.join(row['chord_exclusions']) or 'inside window'
        exclusions[reason] += 1
    return dict(products=len(records), root_calls=roots, primitive_rows=primitive,
                chord_window_counts=exclusions, chord_setup=chord_setup, lehman_setup=lehman_setup)


def study():
    groups = {}
    for bits in WIDTHS:
        selected = cohort(bits)
        costs = {name: Counter() for name in POLICIES}
        records = []
        for p,q in selected:
            n = p*q
            first, chord_hits = {}, {}
            for policy in POLICIES:
                blocks, roots, factors, transcript = search(n,policy,chord_hits)
                if factors != [p,q]:
                    raise ArithmeticError(f'{policy} gave an incorrect factorization of {n}')
                first[policy] = blocks
                if policy == 'raw':
                    raw_transcript = transcript
                if policy == 'sum_mod24_four_primes' and (
                        transcript != raw_transcript or blocks != first['raw']):
                    raise ArithmeticError('A square-preserving filter altered the signal sequence')
                if blocks < first['raw']:
                    raise ArithmeticError('A subset of the raw candidates returned an earlier factor')
                costs[policy].update(blocks_to_factor=blocks, square_roots_to_factor=roots,
                                     later_than_raw=int(blocks>first['raw']),
                                     extra_blocks_vs_raw=blocks-first['raw'])
            records.append(dict(n=str(n), factors=[str(p),str(q)], blocks=[first[name] for name in POLICIES],
                                lehman_comparison=matched_first(n,chord_hits)))
        summary = summarize_matches(records)
        for name in ('raw', 'sum_mod24_four_primes'):
            if summary['root_calls'][name]['chord_roots'] != costs[name]['square_roots_to_factor']:
                raise ArithmeticError('Per-input counts disagree with the existing chord totals')
        groups[str(2*bits)] = dict(totals=costs, products=records, lehman_totals=summary)
    return dict(selection='24 distinct full-width products per group from independently labelled SHA-256 streams. Reject composite odd candidates, equal primes, short products and duplicate pairs. No conditions on search outcomes.',
                measurement='Only the product reaches each search. Blocks include the first successful block. Raw and the square-preserving filter replay every square and factor signal in order over the complete interval. Root totals count discriminant isqrt calls through the first factor.',
                policy_order=list(POLICIES), groups=groups,
                lehman_measurement='Every root-call pair is [chord, Lehman] through the first proper gcd. Lehman uses ascending multipliers and sums in its exact section 2 window. Both methods use the balanced semiprime promise and omit small-factor trial division. Setup counters are separate from discriminant roots. The primitive multiplier, sum and root divide their original values by scale squared, scale and scale respectively. The primitive-row comparisons rank the normalized multipliers. Exclusions test the primitive chord row against the Lehman window, independent of the stopping point.',
                lehman_totals=summarize_matches([row for group in groups.values() for row in group['products']]))


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('First-factor holdout differs from the checked fixture')
    print('Verified five chord policies and four matched Lehman comparisons on 96 independent 24–42-bit products.')
