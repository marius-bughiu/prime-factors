"""Can exact width and ratio bounds discard more Lehman columns before the first split?"""

import json
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from experiments.quotient_strip_lehman_support import (
    FIXTURE as SUPPORT_FIXTURE, MODULUS, SQUARE, SUM24, first_split, integer_radius_levels, public_gap,
)


FIXTURE = SUPPORT_FIXTURE.with_name('quotient-strip-ratio-blocker.json')
METHODS = ('original', 'rounded_lower', 'rounded_both', 'real_integer_radius', 'real_height',
           'ratio_neighbors', 'original_and_real_height', 'original_and_ratio_neighbors')
COUNTERS = ('primitive pairs', 'distinct multipliers', 'aligned sums', 'post-wheel sums')


def support(r):
    columns = {}
    for b in range(1, isqrt(r)+1):
        for a in range(b, min(2*b, r//b)+1):
            if gcd(a, b) == 1:
                columns.setdefault(a*b, []).append((a, b))
    return columns


def bracket(r, low, high):
    """Greatest supported ratio at or below low and least at or above high."""
    left, right = (1, 1), (2, 1)
    for b in range(1, isqrt(r)+1):
        upper = min(2*b, r//b)
        a = min(upper, b*low.numerator//low.denominator)
        if a >= b and a*left[1] > b*left[0]:
            left = (a, b)
        a = max(b, -(-b*high.numerator//high.denominator))
        if a <= upper and a*right[1] < b*right[0]:
            right = (a, b)
    return Fraction(*left), Fraction(*right)


def label_counts(n, k, radius, stop=None):
    """One-endpoint sums followed by the same modulo-24, four-prime and gcd tests."""
    rad = 4*k*n
    low = isqrt(rad-1)+1
    step, residue = (4, k+n) if k%2 else (2, 1)
    z = low+(residue-low)%step
    aligned = screened = 0
    while z*z-rad <= radius*radius and (stop is None or z <= stop):
        aligned += 1
        if SUM24[k*n%24][z%24] and SQUARE[(z*z-rad)%MODULUS] != -1 and gcd(z, k) == 1:
            screened += 1
        z += step
    return aligned, screened


def counts():
    return {span:{method:[0]*len(COUNTERS) for method in METHODS} for span in ('first', 'full')}


def survey(n, expected=None, inspect_pair=None):
    cap = 2**((n.bit_length()+1)//2)-1
    r, hit, work = first_split(n, cap, 'width_gap', 'heap', primitive_sum=True, one_endpoint=True)
    first = [hit[key] for key in ('multiplier', 'label', 'root')]
    if expected is not None and first != expected:
        raise ArithmeticError('Published first split changed')
    lower, partner_upper, width = public_gap(n, r, cap, 'width_gap', Counter())
    upper = isqrt(n)
    partner_lower = -(-n//upper)
    low_ratio, high_ratio = Fraction(n, upper**2), Fraction(n, lower**2)
    left, right = bracket(r, low_ratio, high_ratio)
    columns = support(r)
    ratios = [Fraction(a, b) for pairs in columns.values() for a, b in pairs]
    if left != max(x for x in ratios if x <= low_ratio) or right != min(x for x in ratios if x >= high_ratio):
        raise ArithmeticError('Per-denominator ratio bounds disagree with exhaustive supported ratios')
    small, _, cutoff = integer_radius_levels(n, r)
    t = isqrt(small)
    # The factors enter only the following post-hoc check of the hidden neighbors.
    p, q = hit['factors']
    hleft, hright = bracket(r, Fraction(q, p), Fraction(q, p))
    hidden = []
    witness = None
    totals = counts()
    for k, pairs in columns.items():
        radius = t+int(k <= cutoff)
        pair_counts = [0]*len(METHODS)
        for a, b in pairs:
            original = a*lower-b*partner_upper <= width
            rounded = a*lower-b*partner_upper <= radius
            last = max((b*partner_upper+t)//lower, min(cutoff//b, (b*partner_upper+t+1)//lower))
            if rounded != (a <= last):
                raise ArithmeticError('Closed rounded row cutoff disagrees with the direct inequality')
            rectangle = rounded and b*partner_lower-a*upper <= radius
            low_excess = max(0, a*lower**2-b*n)
            high_excess = max(0, b*n-a*upper**2)
            real_radius = low_excess <= radius*lower and high_excess <= radius*upper
            den = 16*k*(r+1)**2
            num = n*(16*k*(r+1)+1)
            real_height = den*low_excess**2 <= num*lower**2 and den*high_excess**2 <= num*upper**2
            neighbors = a*left.denominator >= b*left.numerator and a*right.denominator <= b*right.numerator
            if (rectangle and not real_radius) or (real_radius and not real_height) or (real_height and not neighbors):
                raise ArithmeticError('An endpoint or ratio implication failed')
            flags = (original, rounded, rectangle, real_radius, real_height, neighbors,
                     original and real_height, original and neighbors)
            for i, flag in enumerate(flags):
                pair_counts[i] += flag
            if (a, b) == inspect_pair:
                witness = dict(k=k, allocation=[a, b], original_radius=width, integer_radius=radius,
                               rounded_lower_gap=a*lower-b*partner_upper,
                               minimum_continuous_gap=str(max(Fraction(low_excess, lower),
                                                              Fraction(high_excess, upper))),
                               classical_gap_squared=str(Fraction(num, den)),
                               accepted_by=[m for m, ok in zip(METHODS, flags) if ok])
            d = abs(a*p-b*q)
            if d <= radius:
                if not all(flags) or Fraction(a, b) not in (hleft, hright):
                    raise ArithmeticError('An actual primitive factor row escaped a width or hidden ratio bound')
                hidden.append((k, a*p+b*q, d))
        for span in totals:
            if span == 'first' and k > first[0]:
                continue
            stop = first[1] if span == 'first' and k == first[0] else None
            aligned, screened = label_counts(n, k, radius, stop)
            for method, num_pairs in zip(METHODS, pair_counts):
                if num_pairs:
                    v = totals[span][method]
                    v[0] += num_pairs
                    v[1] += 1
                    v[2] += aligned
                    v[3] += screened
    if (totals['first']['original'][1:] != [work[key] for key in ('multipliers', 'allowed_candidates',
                                                                  'discriminant_square_roots')]
            or list(min(hidden)) != first or not 1 <= len(hidden) <= 2):
        raise ArithmeticError('Baseline costs or hidden-neighbor first row disagree with the public solver')
    detail = dict(n=str(n), factors=list(map(str, hit['factors'])), public_partner_cap=cap, lower=lower,
                  upper=upper, r=r, first=first, hidden_bracket=[str(hleft), str(hright)],
                  hidden_valid_rows=[list(row) for row in sorted(hidden)],
                  public_bracket_denominators=isqrt(r))
    if inspect_pair is not None:
        if witness is None:
            raise ArithmeticError('Expected comparison allocation was absent')
        detail['comparison_pair'] = witness
    return totals, detail


def summarize(totals):
    result = {}
    for span, methods in totals.items():
        base = methods['original']
        changes = {name:[v-b for v, b in zip(values, base)] for name, values in methods.items() if name != 'original'}
        result[span] = dict(original=base, identical=[name for name, delta in changes.items() if not any(delta)],
                            changes={name:delta for name, delta in changes.items() if any(delta)})
    return result


def study():
    data = json.loads(SUPPORT_FIXTURE.read_text())['groups']
    all_counts = {name:counts() for name in ('published_98', 'holdout_96')}
    hidden = Counter()
    public_denominators = 0
    two_hit_example = None
    for group_name, group in data.items():
        for record in group['records']:
            totals, detail = survey(int(record['n']), record['first'])
            public_denominators += detail['public_bracket_denominators']
            for key, dest in all_counts.items():
                if key == 'holdout_96' and not group_name.endswith('_bit_holdout'):
                    continue
                for span in totals:
                    for mode, values in totals[span].items():
                        for i, value in enumerate(values):
                            dest[span][mode][i] += value
            both = len(detail['hidden_valid_rows']) == 2
            hidden.update(products=1, neighbors_checked=2, both_valid=int(both),
                          primitive_hits=len(detail['hidden_valid_rows']))
            if both and two_hit_example is None:
                two_hit_example = detail
    controls = {}
    # From a separate bounded prime-pair sweep, chosen to exercise genuine differences.
    for n in (36581, 2225719):
        totals, detail = survey(n, inspect_pair=(2, 1))
        detail['changes'] = summarize(totals)
        controls[str(n)] = detail
    return dict(
        scope=('Positive coprime allocations of k≤floor(cuberoot N) with b≤a≤2b. The smaller prime '
               'lies between L=max(ceil(sqrt(N/2)),ceil(N/public partner cap)) and U=floor(sqrt(N)). '
               'Counts cover the original width-clipped heap through its inclusive first square and '
               'the full multiplier range. Every retained column uses the same integer-radius sum window.'),
        methods=('original uses aL−b floor(N/L)≤r+1. rounded_lower uses the integer gap radius '
                 'R(k) instead. rounded_both also requires b ceil(N/U)−aU≤R(k). real_integer_radius '
                 'and real_height minimize |ax−bN/x| over all real x in [L,U], using R(k) and the '
                 'unrounded classical height respectively. ratio_neighbors keeps every fraction between '
                 'the outer supported neighbors of [N/U²,N/L²]. Names beginning original_and intersect '
                 'both tests. Changes are new counts minus the original counts.'),
        count_fields=list(COUNTERS), published={key:summarize(v) for key, v in all_counts.items()},
        public_bracket_setup=dict(denominators_visited=public_denominators,
                                  integer_divisions_in_loop=3*public_denominators),
        hidden_posthoc=dict(counts=hidden, two_hit_example=two_hit_example), separately_selected=controls)


if __name__=='__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Width and ratio comparison differs from its fixture')
    print('Verified real and integer width bounds on all 98 published products and two separate controls.')
