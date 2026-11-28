"""Which residue tests preserve every perfect square in a weighted chord search?"""

import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

from experiments.quotient_strip_farey import FareyWalk, chord_bounds, convergent, public_controls
from experiments.quotient_strip_levels import schedule
from experiments.quotient_strip_localization import holdout_cohort, ratio_cohort
from experiments.quotient_strip_prime_sieve import MODULUS, SQUARE


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-global-squares.json'
METHODS = ('raw', 'weighted_exact24', 'disc_mod24', 'sum_mod24', 'sum_mod24_four_primes',
           'sum_mod24_four_primes_content')
SQUARE24 = frozenset(i*i % 24 for i in range(24))
SUM24 = tuple(tuple(any((a*(z-a)-k) % 24 == 0 for a in range(24)) for z in range(24))
              for k in range(24))


def reference_tables():
    # Build from unordered-factor-free multiplication, independently of the z-a construction.
    pairs = {(a*b % 24,(a+b) % 24) for a in range(24) for b in range(24)}
    accepted = {(k,z) for k in range(24) for z in range(24) if SUM24[k][z]}
    squares = {(k,z) for k in range(24) for z in range(24) if (z*z-4*k) % 24 in SQUARE24}
    if pairs != accepted or not accepted.issubset(squares):
        raise ArithmeticError('Modulo-24 pair table disagrees with independent enumeration')
    return dict(residue_pairs=24**2, square_residues=len(squares), sum_pairs=len(accepted))


def targets(n, setup=None):
    start, stop, width = schedule(n)
    work = Counter() if setup is None else setup
    work['schedule_band_square_roots'] += 2
    work['nearest_sixth_root_searches'] += 1
    walk = FareyWalk(max(1,(width-1)//2))
    for i,a in enumerate(range(start,stop+1,width)):
        b = min(stop,a+width-1)
        if a == b:
            yield i,a,b,0,0,0,-1
            continue
        cap = max(1,(b-a)//2)
        if b-a+1 == width:
            u,v = walk.choose(n,a*b,work)
        else:
            (u,v),_ = convergent(n,a*b,cap,work,'cf')
        if not (1<=v<=cap and abs(u*a*b-v*n)*(cap+1)<=a*b):
            raise ArithmeticError('Direction certificate failed')
        work['direction_certificates'] += 1
        low,high = chord_bounds(n,a,b,u,v)
        work['endpoint_divisions'] += 2
        yield i,a,b,u,v,low,high


def scan(n, method):
    if n<9 or gcd(n,24)!=1 or method not in METHODS:
        raise ValueError('Expected a registered policy and N>=9 coprime to 24')
    all_squares, signals = [], []
    work = Counter()
    seen = set()
    first = None
    for j,a,b,u,v,low,high in targets(n):
        work['blocks'] += 1
        if a == b:
            work['singleton_divisions'] += 1
            if n % a == 0 and first is None:
                first = dict(block=j,label=None,discriminant=None,weights=None,
                             factors=[a,n//a],work=dict(work,distinct_discriminants=len(seen)))
            continue
        if low > high:
            continue
        uv = u*v
        k = uv*n
        if method == 'weighted_exact24':
            allowed = gcd(u+v*n,24)
            work['weighted_mod24_setup'] += 1
        elif method.startswith('sum_mod24'):
            allowed = SUM24[k % 24]
            work['product_mod24_lookups'] += 1
        for z in range(low,high+1):
            work['raw_labels'] += 1
            disc = z*z-4*k
            if disc < 0:
                continue
            work['nonnegative_labels'] += 1
            if method == 'weighted_exact24':
                work['weighted_mod24_tests'] += 1
                if gcd(z,24) != allowed:
                    continue
            if method == 'disc_mod24':
                work['discriminant_mod24_tests'] += 1
                if disc%24 not in SQUARE24:
                    continue
            if method.startswith('sum_mod24'):
                work['sum_mod24_tests'] += 1
                if not allowed[z%24]:
                    continue
            if 'four_primes' in method:
                work['packed_four_prime_tests'] += 1
                if SQUARE[disc%MODULUS] == -1:
                    continue
            scale = 1
            reduced = disc
            if method.endswith('content'):
                work['content_gcds'] += 1
                content = gcd(z*z,k)
                if content > 1:
                    work['content_square_roots'] += 1
                    scale = isqrt(content)
                    if scale*scale != content:
                        work['content_rejections'] += 1
                        continue
                    work['normalized_divisions'] += 1
                    reduced = disc//content
                    if reduced*content != disc:
                        raise ArithmeticError('Square content did not divide the discriminant')
            work['discriminant_square_roots'] += 1
            seen.add(disc)
            root = isqrt(reduced)
            if root*root != reduced:
                continue
            root *= scale
            if root*root != disc:
                raise ArithmeticError('Normalized root failed the original equation')
            if (z-root)%2:
                raise ArithmeticError('Integral discriminant square has incompatible parity')
            A,B = (z-root)//2, (z+root)//2
            if A*B!=k or gcd(z*z,k)!=gcd(A,B)**2:
                raise ArithmeticError('Pair or content identity failed')
            all_squares.append((j,u,v,z,disc))
            proper = None
            for value in ((z-root,z+root) if root else (z,)):
                work['signal_gcds'] += 1
                f = gcd(value,n)
                if 1<f<n:
                    mate, rem = divmod(n,f)
                    work['signal_pair_divisions'] += 1
                    if rem or f*mate != n:
                        raise ArithmeticError('Incorrect factor from gcd')
                    proper = sorted((f,mate))
                    break
            if proper is not None:
                signals.append((j,z,tuple(proper)))
                if first is None:
                    first = dict(block=j,label=z,weights=[u,v],discriminant=disc,root=root,factors=proper,
                                 work=dict(work,distinct_discriminants=len(seen)))
    return dict(work,distinct_discriminants=len(seen)),first,all_squares,signals


def compare(products):
    totals = {name: {'complete':Counter(),'to_first':Counter(),'events':Counter()} for name in METHODS}
    details = {}
    for n,p,q in products:
        real = [p,q]
        base_squares = base_signals = None
        for name in METHODS:
            work,first,squares,signals = scan(n,name)
            if first is None or first['factors'] != real or any(sorted(pair)!=real for _,_,pair in signals):
                raise ArithmeticError(f'{name}: global gcd factors disagree for {n}')
            if name == 'raw':
                base_squares,base_signals = squares,signals
                base_first = first['block']
            elif name != 'weighted_exact24' and (squares!=base_squares or signals!=base_signals):
                raise ArithmeticError(f'{name} removed or introduced a perfect square or factor signal')
            if name != 'weighted_exact24' and first['block'] != base_first:
                raise ArithmeticError(f'{name} changed first-hit block')
            out = totals[name]
            out['complete'].update(work)
            out['to_first'].update(first['work'])
            out['events'].update(perfect_square_occurrences=len(squares), gcd_split_occurrences=len(signals),
                                 missed_squares_vs_raw=len(base_squares)-len(squares),
                                 missed_splits_vs_raw=len(base_signals)-len(signals),
                                 later_first_blocks_vs_raw=int(first['block']>base_first),
                                 extra_blocks_to_first=first['block']-base_first)
            if len(products)==1:
                details[name] = {k:v for k,v in first.items() if k!='work'}
    result = dict(products=len(products),methods=totals)
    if details:
        result['first_factors'] = details
    return result


def lehman_first(n, method):
    """Equation (2.1) of Lehman (1974), with k and the permitted sums in ascending order."""
    if method not in ('raw', 'disc_mod24', 'sum_mod24', 'sum_mod24_four_primes'):
        raise ValueError('Unknown Lehman screening policy')
    work = Counter()
    r = 0
    for bit in reversed(range((n.bit_length()+2)//3)):
        trial = r + (1 << bit)
        work['cube_root_power_comparisons'] += 1
        if trial**3 <= n:
            r = trial
    for k in range(1, r+1):
        product = k*n
        radicand = 4*product
        denominator = 8*k*(r+1)
        low = isqrt(radicand-1)+1
        high = isqrt(radicand*(denominator+1)**2)//denominator
        work['multipliers'] += 1
        work['endpoint_square_roots'] += 2
        work['endpoint_divisions'] += 1
        # For odd k, the required class modulo four already gives the required parity.
        step, residue = (4, k+n) if k % 2 else (2, 1)
        first = low + (residue-low) % step
        work['congruence_alignments'] += 1
        if first > high:
            continue
        if method.startswith('sum_mod24'):
            allowed = SUM24[product % 24]
            work['product_mod24_lookups'] += 1
        for z in range(first, high+1, step):
            work['allowed_candidates'] += 1
            disc = z*z-radicand
            if method == 'disc_mod24':
                work['discriminant_mod24_tests'] += 1
                if disc % 24 not in SQUARE24:
                    continue
            if method.startswith('sum_mod24'):
                work['sum_mod24_tests'] += 1
                if not allowed[z % 24]:
                    continue
            if method == 'sum_mod24_four_primes':
                work['packed_four_prime_tests'] += 1
                if SQUARE[disc % MODULUS] == -1:
                    continue
            work['discriminant_square_roots'] += 1
            root = isqrt(disc)
            if root*root != disc:
                continue
            for entry in (z-root, z+root):
                work['signal_gcds'] += 1
                factor = gcd(entry, n)
                if 1 < factor < n:
                    mate, rem = divmod(n, factor)
                    work['signal_pair_divisions'] += 1
                    if rem or factor*mate != n:
                        raise ArithmeticError('Invalid Lehman gcd split')
                    hit = dict(multiplier=k, label=z, root=root, factors=sorted((factor,mate)))
                    return r, hit, dict(work)
    raise ArithmeticError('No factor found in the bounded Lehman reference')


def lehman_control(n, chord):
    """Count the two schedules through their first split on the pre-existing 46-bit holdout."""
    policies = ('raw', 'disc_mod24', 'sum_mod24', 'sum_mod24_four_primes')
    methods = {}
    for method in policies:
        limit, hit, methods[method] = lehman_first(n, method)
        if method == 'raw':
            reference = hit
        elif hit != reference:
            raise ArithmeticError('Safe residue test changed the first Lehman square')
    p, q = hit['factors']
    if not (p*q == n and n <= 2*p*p and limit**3 <= n < (limit+1)**3):
        raise ArithmeticError('Control does not satisfy the balanced interval and cube-root bounds')
    normalized = {}
    for method in ('raw', 'weighted_exact24'):
        event = chord['first_factors'][method]
        u, v = event['weights']
        z, root = event['label'], event['root']
        scale = gcd((z-root)//2, (z+root)//2)
        if (event['factors'] != hit['factors'] or u*v != scale**2*hit['multiplier']
                or z != scale*hit['label'] or root != scale*hit['root']):
            raise ArithmeticError('Chord and Lehman squares have different primitive data')
        normalized[method] = dict(block=event['block'], multiplier=u*v, scale=scale)
    setup = Counter()
    for index, *_ in targets(n, setup):
        if index == normalized['raw']['block']:
            break
    return dict(
        control='modular-hyperbola-holdout-binary-46',
        source='R. Sherman Lehman, Factoring Large Integers (1974), section 2, equation (2.1), https://doi.org/10.1090/S0025-5718-1974-0340163-2',
        scope='Ascending k and permitted sums through the first verified nontrivial gcd. Both scans use the balanced semiprime promise, which puts the smaller prime above sqrt(N/(r+1)) for r>1. Small-factor trial divisions are omitted. Known factors are used only to verify results.',
        costs='The Lehman schedules count two exact endpoint roots and one endpoint division per multiplier. The chord setup records the actual Farey updates, separate from its existing through-first square counts. Both use fixed shared screening tables. These are arithmetic counts for this control.',
        multiplier_limit=limit, first_factor=hit, methods=methods,
        normalized_chord_hits=normalized, chord_setup_through_raw_first=dict(setup),
    )


def study():
    groups = {}
    for name,cohort in (('ratio',ratio_cohort()),('holdout',holdout_cohort())):
        groups[name] = compare([(p*q,p,q) for p,q in cohort])
    controls = public_controls()
    for name,row in controls.items():
        n = int(row['n'])
        p,q = sorted(int(prime) for prime in row['factors'])
        groups[name] = compare([(n,p,q)])
    return dict(scope='Only the product reaches the ascending search. Raw uses every nonnegative chord discriminant. The ordered sequence of every perfect-square occurrence and every nontrivial gcd is checked against raw, including after the first hit. The weighted exact24 row has permission to discard raw squares.',
                costs='All policies first form the discriminant and test its sign. Distinct discriminants count original integers, even after content normalization. Each content isqrt is charged separately. Fixed residue tables, common Farey direction setup, integer bound construction and independent answer checks are excluded.',
                sums24=reference_tables(), groups=groups,
                lehman_reference=lehman_control(int(controls['modular-hyperbola-holdout-binary-46']['n']),
                                                groups['modular-hyperbola-holdout-binary-46']))


if __name__=='__main__':
    result = study()
    if result != json.loads(FIXTURE.read_text()):
        raise SystemExit('Global square comparison differs from reviewed fixture')
    print('Verified all perfect-square occurrences and first-factor events on 165 products.')
