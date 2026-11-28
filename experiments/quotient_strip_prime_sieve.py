"""Measure exact odd-prime screens on the public ascending quotient-strip search."""

import argparse
import json
import platform
from collections import Counter
from math import gcd, isqrt, prod
from statistics import median
from time import process_time_ns

from experiments.quotient_strip_farey import (
    FIXTURE as FAREY_FIXTURE, FareyWalk, admissible_levels, chord_bounds, convergent, public_controls,
)
from experiments.quotient_strip_levels import schedule, simple_odd
from experiments.quotient_strip_localization import direct_trial, holdout_cohort, ratio_cohort


FIXTURE = FAREY_FIXTURE.with_name('quotient-strip-prime-sieve.json')
PRIMES = (5, 7, 11, 13)
METHODS = ('mod24', 'weight_gcd', 'square_residues', 'prime_images', 'packed_images',
           'packed_images_weight_gcd')
MODULUS = prod(PRIMES)
SQUARES = {p: frozenset(x*x % p for x in range(p)) for p in PRIMES}


def exact_local(n, u, v, z, p):
    """Factor-pair image over F_p, including zero residues for any of the inputs."""
    if u == v == 0:
        return z == 0
    if u*v == 0:
        return n == 0 or z != 0
    return (z*z-4*u*v*n) % p in SQUARES[p]


def packed_tables():
    zero, square = [], []
    for t in range(MODULUS):
        mask = sum(1 << i for i, p in enumerate(PRIMES) if t % p == 0)
        zero.append(mask)
        square.append(mask if all(t % p in SQUARES[p] for p in PRIMES) else -1)
    return tuple(zero), tuple(square)


ZERO, SQUARE = packed_tables()


def local_checks():
    inspections = Counter()
    for p in PRIMES:
        products = [[(x,y) for x in range(p) for y in range(p) if x*y % p == n] for n in range(p)]
        for n, pairs in enumerate(products):
            for u in range(p):
                for v in range(p):
                    image = {(u*x+v*y) % p for x,y in pairs}
                    for z in range(p):
                        expected = z in image
                        if exact_local(n,u,v,z,p) != expected:
                            raise ArithmeticError('Weighted prime image disagrees with pair enumeration')
                        inspections['quadruples'] += 1
                        if u or v:
                            # A primitive pair of weights cannot both vanish at this prime.
                            delta = (z*z-4*u*v*n) % p
                            compressed = delta in SQUARES[p] and not (
                                delta == 0 and u*v % p == 0 and n != 0)
                            if compressed != expected:
                                raise ArithmeticError('Compressed prime image failed')
                        if not u or not v:
                            inspections['degenerate_weight_quadruples'] += 1
                        if not expected and (z*z-4*u*v*n) % p in SQUARES[p]:
                            inspections['square_only_false_positives'] += 1
    return inspections


def accepts(n, uv, z, disc, method, work, unit_mask):
    if method == 'square_residues':
        for p in PRIMES:
            work['square_residue_lookups'] += 1
            if disc % p not in SQUARES[p]:
                return False
    elif method == 'prime_images':
        for p in PRIMES:
            work['square_residue_lookups'] += 1
            rem = disc % p
            if rem not in SQUARES[p]:
                return False
            if rem == 0:
                work['zero_disc_weight_remainders'] += 1
                if uv % p == 0:
                    work['zero_disc_product_remainders'] += 1
                    if n % p:
                        return False
    elif method.startswith('packed_images'):
        work['packed_discriminant_lookups'] += 1
        residue = SQUARE[disc % MODULUS]
        if residue == -1:
            return False
        if residue:
            work['packed_weight_lookups'] += 1
            if residue & ZERO[uv % MODULUS] & unit_mask:
                return False
    if method in ('weight_gcd','packed_images_weight_gcd'):
        work['weight_gcds'] += 1
        common = gcd(z,uv)
        if common > 1:
            work['weight_gcd_remainders'] += 1
            if n % common:
                work['weight_gcd_rejections'] += 1
                return False
    return True


def scan(n, method, stop=False, cutoff=None, global_gcd=False, event=None):
    if global_gcd and not stop:
        raise ValueError('Global gcd control requires a first-hit scan')
    if method not in METHODS or n < 9 or gcd(n,24) != 1:
        raise ValueError('Expected a registered method and N ≥ 9 coprime to 24')
    low, high, width = schedule(n)
    limit = max(1,(width-1)//2)
    walk = FareyWalk(limit)
    work = Counter()
    if method.startswith('packed_images'):
        unit_mask = ~ZERO[n % MODULUS]
        work['packed_product_lookups'] = 1
    else:
        unit_mask = 0
    hits, seen = [], set()
    first = None
    for a in range(low, high+1, width):
        b = min(high, a+width-1)
        if cutoff is not None and b >= cutoff:
            break
        work['blocks'] += 1
        if a == b:
            work['direct_remainders'] += 1
            block_hits = [a] if n % a == 0 else []
        else:
            if b-a+1 == width:
                u, v = walk.choose(n,a*b,work)
            else:
                (u,v), _ = convergent(n,a*b,max(1,(b-a)//2),work,'tail_divmods')
            cap = max(1,(b-a)//2)
            if not 1 <= v <= cap or abs(u*a*b-v*n)*(cap+1) > a*b:
                raise ArithmeticError('Invalid chord direction')
            L,H = chord_bounds(n,a,b,u,v)
            work['endpoint_divisions'] += 2
            block_hits = []
            if L > H:
                continue
            for z in admissible_levels(L,H,(u+(n%24)*v)%24,24,True,work):
                work['mod24_labels'] += 1
                uv = u*v
                disc = z*z-4*uv*n
                if disc < 0:
                    continue
                work['nonnegative_labels'] += 1
                if not accepts(n,uv,z,disc,method,work,unit_mask):
                    continue
                work['square_roots'] += 1
                seen.add(disc)
                root = isqrt(disc)
                if root*root != disc:
                    continue
                numerators = (z-root,z+root) if root else (z,)
                if global_gcd:
                    for value in numerators:
                        work['square_signal_gcds'] += 1
                        factor = gcd(value,n)
                        if 1 < factor < n:
                            partner, rem = divmod(n,factor)
                            work['signal_pair_divmods'] += 1
                            if rem or factor*partner != n:
                                raise ArithmeticError('Invalid gcd factor')
                            pair = sorted((factor,partner))
                            if event is not None:
                                event.update(block_index=work['blocks']-1, block=[a,b], weights=[u,v],
                                             label=z, discriminant=disc, root=root,
                                             recovered=[str(x) for x in pair], source='square gcd')
                            result = dict(work, distinct_discriminants=len(seen))
                            return pair[:1], result, result
                for numerator in numerators:
                    work['root_divmods'] += 1
                    x,remainder = divmod(numerator,2*u)
                    if not remainder and a <= x <= b:
                        work['direct_remainders'] += 1
                        y, remainder = divmod(n,x)
                        if not remainder and u*x+v*y == z:
                            block_hits.append(x)
                if block_hits and first is None:
                    first = dict(work, distinct_discriminants=len(seen))
                    if stop:
                        if event is not None:
                            event.update(block_index=work['blocks']-1, block=[a,b], weights=[u,v],
                                         label=z, discriminant=disc, root=root,
                                         recovered=[str(block_hits[0]),str(n//block_hits[0])], source='in strip')
                        return block_hits[:1], first, first
        hits.extend(block_hits)
        if block_hits and first is None:
            first = dict(work, distinct_discriminants=len(seen))
            if stop:
                if event is not None:
                    event.update(block_index=work['blocks']-1, block=[a,b],
                                 recovered=[str(a),str(n//a)], source='singleton')
                return hits[:1], first, first
    return hits, dict(work,distinct_discriminants=len(seen)), first


def weight_examples():
    # Both examples were selected after looking for rejected lines; no frequency is inferred.
    examples = []
    for n,a,z,p,q in ((14317,85,1267,103,139),(7306591,1940,89815,2417,3023)):
        origin,stop,width = schedule(n)
        b = min(a+width-1,stop)
        if (a-origin) % width or b >= p or p*q != n:
            raise ArithmeticError('Example is not a scheduled block before the known prime')
        (u,v), _ = convergent(n,a*b,max(1,(b-a)//2),Counter(),'cf')
        L,H = chord_bounds(n,a,b,u,v)
        if z not in admissible_levels(L,H,(u+n*v)%24,24,True,Counter()):
            raise ArithmeticError('Example fails the original exact24 screen')
        disc = z*z-4*u*v*n
        common = gcd(z,u*v)
        if n % common == 0 or disc <= 0 or isqrt(disc)**2 == disc:
            raise ArithmeticError('Expected a nonsquare rejected by the weight gcd')
        accepted = []
        residues = []
        for prime in PRIMES:
            residues.append(disc % prime)
            if disc % prime not in SQUARES[prime]:
                raise ArithmeticError('Selected discriminant fails ordinary square screening')
            if any(x*y % prime == n % prime and (u*x+v*y-z) % prime == 0
                   for x in range(prime) for y in range(prime)):
                accepted.append(prime)
        examples.append(dict(product=str(n),factors=[str(p),str(q)],block=[a,b],direction=[u,v],
                             label=z,discriminant=disc,square_residues=residues,
                             passing_exact_images=accepted,weight_gcd=common))
    return examples


def global_stopping(products):
    """Compare matched global gcd and in-block stopping for the same residue policies."""
    methods = ('mod24','weight_gcd','square_residues','packed_images','packed_images_weight_gcd')
    totals = {method: Counter() for method in methods}
    examples = {}
    for n,p in products:
        ordinary, interval, _ = scan(n,'mod24',stop=True)
        if ordinary != [p]:
            raise ArithmeticError('The in-block stopping control lost the reference factor')
        initial = None
        for method in methods:
            event = {}
            hits, cost, _ = scan(n,method,stop=True,global_gcd=True,event=event)
            if hits != [p] or event['recovered'] != [str(p),str(n//p)]:
                raise ArithmeticError(f'{method} global gcd gave a wrong first factor')
            j = event['block_index']
            if initial is None:
                initial = j
            base_j = interval['blocks']-1
            if j > base_j:
                raise ArithmeticError('Global gcd took more blocks than the in-strip winning block')
            report = totals[method]
            report['blocks'] += cost['blocks']
            report['blocks_saved_vs_in_strip'] += base_j-j
            report['earlier_than_in_strip' if j < base_j else 'tied_in_strip'] += 1
            order = 'later' if j>initial else 'earlier' if j<initial else 'tied'
            report[order+'_vs_global_mod24'] += 1
            for field in ('square_roots','distinct_discriminants','square_signal_gcds','signal_pair_divmods',
                          'weight_gcds','weight_gcd_remainders','packed_discriminant_lookups',
                          'packed_weight_lookups','square_residue_lookups'):
                report[field] += cost.get(field,0)
            if len(products) == 1:
                examples[method] = dict(in_strip_block=base_j, **event)
    return dict(comparison=totals, first_events=examples) if examples else dict(comparison=totals)


def group(products, prior):
    stages = ('complete', 'to_first', 'before_factor_block')
    reports = {name: {stage: Counter() for stage in stages} for name in METHODS}
    direct = Counter()
    for n,expected in products:
        p, first_divs, all_divs = direct_trial(n)
        if simple_odd(n,False) != [expected] or p != expected:
            raise ArithmeticError('Trial division disagrees with expected unique divisor')
        direct.update(to_first=first_divs, before_factor=first_divs-1, complete=all_divs)
        for name in METHODS:
            hits,total,first = scan(n,name)
            if hits != [expected] or not first:
                raise ArithmeticError(f'{name} lost a factor at {n}')
            reports[name]['complete'].update(total)
            reports[name]['to_first'].update(first)
            # The first product-only scan supplies the cutoff for an accounting replay.
            prefix_hits, before, _ = scan(n, name, cutoff=hits[0])
            if prefix_hits:
                raise ArithmeticError('Unexpected factor strictly before the first-hit block')
            reports[name]['before_factor_block'].update(before)
    keys = ('blocks','mod24_labels','nonnegative_labels','square_roots','distinct_discriminants',
            'square_residue_lookups','zero_disc_weight_remainders','zero_disc_product_remainders',
            'packed_product_lookups','packed_discriminant_lookups','packed_weight_lookups',
            'weight_gcds','weight_gcd_remainders','weight_gcd_rejections','root_divmods','direct_remainders')
    packed = {}
    for mode in stages:
        if mode in prior:
            reference = prior[mode]
            base = reports['mod24'][mode]
            if (base['blocks'],base['mod24_labels'],base['square_roots']) != (
                    reference['strips'],reference['tested_levels'],reference['discriminant_square_roots']):
                raise ArithmeticError('Original Farey baseline differs')
        if (reports['prime_images'][mode]['square_roots'],reports['prime_images'][mode]['distinct_discriminants']) != (
                reports['packed_images'][mode]['square_roots'],reports['packed_images'][mode]['distinct_discriminants']):
            raise ArithmeticError('Two exact-image implementations disagree')
        packed[mode] = {name: {k: reports[name][mode][k] for k in keys if reports[name][mode][k]}
                        for name in METHODS}
    return dict(products=len(products), direct_odd_remainders=direct, methods=packed,
                global_first=global_stopping(products))


def study():
    controls = local_checks()
    oracle = json.loads(FAREY_FIXTURE.read_text())['groups']
    groups = {}
    for name,pairs in (('ratio',ratio_cohort()),('holdout',holdout_cohort())):
        groups[name] = group([(p*q,p) for p,q in pairs],oracle[name]['methods']['farey_exact24'])
    for name,row in public_controls().items():
        n,p = int(row['n']),int(row['factors'][0])
        groups[name] = group([(n,p)],oracle[name]['methods']['farey_exact24'])
        for method in METHODS:
            stopped,work,_ = scan(n,method,True)
            if stopped != [p] or work != scan(n,method)[2]:
                raise ArithmeticError('Explicit stop differs from first-hit snapshot')
    for n in (385385,715715,1225,1001,101):
        expected = simple_odd(n,False)
        for method in METHODS:
            hits,_,first = scan(n,method)
            stopped,work,_ = scan(n,method,True)
            if sorted(hits) != expected or stopped != hits[:1] or (first and first!=work):
                raise ArithmeticError('Zero/multiple-hit or auxiliary-prime-divisor control failed')
    return dict(scope='Identical ascending chord blocks with an exact modulo-24 factor-image filter. All additional screens run only on nonnegative discriminants. Each occurrence still gets its own square root; the distinct counter measures possible sharing within each input. To-first includes the winning label. Before-factor-block counts only blocks ending strictly below the recovered divisor.',
                costs='Prime-square lookups use one residue remainder and one fixed table lookup. The packed method uses a 5005-entry square-and-zero-mask table and a 5005-entry zero-mask table shared across inputs, with no charged construction per input. Weight gcd remainders are conditional. Common schedule, chord and exact24 costs are detailed in quotient-strip-farey.json.',
                global_scope='After a surviving perfect square try gcd(z-root,N), then gcd(z+root,N) as needed, even when neither factor lies in the strip. This can return a factor from a label outside the exact local factor-pair image. No full-size products are used.',
                controls=controls, weight_examples=weight_examples(), groups=groups)


def timings():
    print(platform.python_implementation(),platform.python_version(),platform.platform())
    print('Median CPU ms, five measured runs after a warm-up. Search counters and distinct-value sets included; fixed tables and post-run answer checks excluded.')
    for name,row in public_controls().items():
        n,p = int(row['n']),int(row['factors'][0])
        for mode in ('complete', 'first_in_strip', 'first_global'):
            stop = mode != 'complete'
            names = (*METHODS,'direct_odd')
            samples = {method: [] for method in names}
            for rep in range(6):
                for method in names[rep:]+names[:rep]:
                    start = process_time_ns()
                    if method == 'direct_odd':
                        hits = simple_odd(n,stop)
                    else:
                        hits = scan(n,method,stop,global_gcd=(mode=='first_global'))[0]
                    elapsed = process_time_ns()-start
                    if hits != [p]:
                        raise ArithmeticError('Timed scan disagrees with expected factor')
                    if rep:
                        samples[method].append(elapsed)
            print(name,mode, {k:round(median(v)/1e6,3) for k,v in samples.items()})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings',action='store_true',help='time both prior larger controls in CPU milliseconds')
    args = parser.parse_args()
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Prime-sieve measurements differ from the reviewed fixture')
    print('Verified six scans and weighted prime images.')
    if args.timings:
        timings()
