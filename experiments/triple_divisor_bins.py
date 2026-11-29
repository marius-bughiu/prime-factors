"""Minimum-period three-bin cancellations of two independent nuisance directions."""

import argparse
import json
from collections import Counter, defaultdict, deque
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from experiments import coupled_divisor_bins as coupled
from experiments import divisor_alias_interval as fourier
from experiments import divisor_grid_census as grid


RECEIPT = Path(__file__).resolve().parents[1] / 'benchmarks' / 'triple-divisor-bins.json'
PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31)
CONTROLS = (77, 221, 323)


def peel(n, rows, work):
    """A nuisance in a single surviving row forces that row's weight to be zero."""
    supports = [set(row) - {n} for row in rows]
    containing = defaultdict(set)
    for i, support in enumerate(supports):
        for core in support:
            containing[core].add(i)
    work['incidences_indexed'] += sum(map(len, supports))
    work['initial_column_sizes_checked'] += len(containing)
    pending = deque(core for core, members in containing.items() if len(members) == 1)
    # A row with no nuisance cannot occur in a genuine circuit of rank two.
    live = {i for i, support in enumerate(supports) if support}
    while pending:
        members = containing[pending.popleft()]
        work['peeling_queue_pops'] += 1
        if not members:
            continue
        i = next(iter(members))
        live.remove(i)
        for core in supports[i]:
            containing[core].remove(i)
            if len(containing[core]) == 1:
                pending.append(core)
        work['peeled_rows'] += 1
        work['incidences_removed'] += len(supports[i])
    return sorted(live), containing, supports


def candidate_triples(n, rows, work):
    live, containing, supports = peel(n, rows, work)
    for anchor in live:
        if not rows[anchor][n]:
            continue
        work['remaining_target_rows'] += 1
        for peer in live:
            if peer == anchor or (peer < anchor and rows[peer][n]):
                continue
            work['anchor_peer_pairs'] += 1
            required = supports[anchor] ^ supports[peer]
            allowed = supports[anchor] | supports[peer]
            # The third row must cover the symmetric difference and introduce no
            # new core. Start with the shortest required posting list when possible.
            work['required_column_sizes_checked'] += len(required)
            if required:
                rarest = min(required, key=lambda t: (len(containing[t]), t))
                candidates = containing[rarest]
            else:
                candidates = live
            for third in candidates:
                work['third_row_visits'] += 1
                if third <= peer or third == anchor or (third < anchor and rows[third][n]):
                    continue
                work['support_containment_checks'] += 1
                if required <= supports[third] <= allowed:
                    work['triples_passing_support'] += 1
                    yield tuple(sorted((anchor, peer, third))), sorted(allowed)


def null_weights(rows, cores, work):
    """Two independent nuisance columns fix the weight ratios by their cross product."""
    a, b, c = rows
    k = cores[0]
    for t in cores[1:]:
        u, v, w = b[k]*c[t]-b[t]*c[k], c[k]*a[t]-c[t]*a[k], a[k]*b[t]-a[t]*b[k]
        work['cross_products'] += 1
        if u or v or w:
            break
    else:
        return None
    if not (u and v and w):
        return None
    for t in cores:
        work['three_term_dots'] += 1
        if u*a[t] + v*b[t] + w*c[t]:
            return None
    return u, v, w


def search(n, terms, limit):
    work = Counter()
    for m in range(1, limit+1):
        work['periods'] += 1
        rows, constants = coupled.grid_rows(terms, m, work)
        choices = []
        for residues, cores in candidate_triples(n, rows, work):
            selected = [rows[i] for i in residues]
            weights = null_weights(selected, cores, work)
            if weights is None:
                continue
            gain = sum(w*row[n] for w, row in zip(weights, selected))
            if not gain:
                continue
            scale = gcd(*weights) * (1 if gain > 0 else -1)
            weights = tuple(w//scale for w in weights)
            gain //= scale
            base = sum(w*constants[i] for w, i in zip(weights, residues)) + gain*(n+1)
            choices.append(coupled.GridChoice(m, residues, weights, gain, base))
        if choices:
            work['solutions_at_first_period'] = len(choices)
            choice = min(choices, key=lambda x: (x.amplification, x.residues))
            equations = [dict(residue=i, constant=constants[i],
                              sigma={str(t): w for t, w in sorted(rows[i].items())}) for i in choice.residues]
            return choice, equations, dict(work)
    return None, [], dict(work)


def replay(n, choice, equations, factors):
    certificate = coupled.certify(n, choice)
    bins, setup = coupled.histogram(n, choice.period)
    observations = coupled.projected_readings(n, choice, bins, require_split=False)
    raw = coupled.raw_readings(n, choice, bins, require_split=False)
    exact_bins = []
    direct_work = []
    for residue in choice.residues:
        exact, work = grid.direct_zero_bin(n, choice.period, -residue)
        if exact != bins[residue]:
            raise ArithmeticError('Independent exact mean disagrees with ordered histogram')
        exact_bins.append(exact)
        direct_work.append(work)
    target_sum = sum(map(int, factors))
    for result in (observations['result'], raw['result']):
        first, last = result['even_interval']
        if not first <= target_sum <= last or (first == last and result['factors'] != factors):
            raise ArithmeticError('Independent trial split disagrees with certified interval')
    if sum(w*x for w, x in zip(choice.weights, exact_bins)) != choice.intercept+choice.gain*target_sum:
        raise ArithmeticError('Direct bins disagree with recovered identity')
    return dict(equations=equations, residues=list(choice.residues), weights=list(choice.weights),
                gain=choice.gain, intercept=choice.intercept, certificate=certificate, histogram_setup=setup,
                normalized_projection=observations, raw_complex=raw, exact_bins=exact_bins,
                direct_exact_bin_work=direct_work)


def trial(n):
    remainders = 0
    for d in range(5, isqrt(n)+1, 2):
        if d % 3:
            remainders += 1
            if n % d == 0:
                return [str(d), str(n//d)], remainders
    raise ArithmeticError('No trial split found')


def study():
    pi = fourier.verify_pi()
    rows, controls = [], []
    comparison = Counter(shorter=0, tied=0, longer=0)
    totals = {name: Counter() for name in ('setup', 'single', 'pair', 'triple')}
    # Only the products cross the boundary into the three searches.
    for n in sorted(p*q for p, q in combinations(PRIMES, 2)):
        terms, setup = coupled.prepare(n)
        single, _, single_work = coupled.search(n, terms, False, n)
        pair, _, pair_work = coupled.search(n, terms, True, n)
        triple, equations, triple_work = search(n, terms, n)
        if any(x is None for x in (single, pair, triple)):
            raise ArithmeticError('No candidate within the stated period cap')
        work = dict(setup=setup, single=single_work, pair=pair_work, triple=triple_work)
        for name, counts in work.items():
            totals[name].update(counts)
        summary = {name: dict(period=x.period, normalized_readings=x.period//2+1,
                              gain=x.gain, error_amplification=str(x.amplification))
                   for name, x in [('single', single), ('pair', pair), ('triple', triple)]}
        prior = min(single.period, pair.period)
        outcome = 'shorter' if triple.period < prior else 'longer' if triple.period > prior else 'tied'
        comparison[outcome] += 1
        factors, tests = trial(n)
        rows.append(dict(n=str(n), **summary, direct_trial_remainders=tests))
        if n in CONTROLS:
            controls.append(dict(n=str(n), discovery_work=work, post_discovery_trial_factors=factors,
                                 **replay(n, triple, equations, factors)))
    return dict(population='All 36 products of two distinct primes in [5,31]. All three searches '
                'try successive periods up to the input, stopping at their first solution. Triples '
                'must use all three weights with exactly two independent nuisance directions.',
                comparison_with_shortest_single_or_pair=dict(comparison), costs={k: dict(v) for k,v in totals.items()},
                pi_certificate=pi, census=rows, controls=controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare the full replay with the saved receipt')
    args = parser.parse_args()
    result = study()
    if args.check:
        if result != json.loads(RECEIPT.read_text()):
            raise SystemExit('Triple divisor-bin receipt differs from replay')
        print('Verified 36 three-bin period comparisons and three bounded measurement controls.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
