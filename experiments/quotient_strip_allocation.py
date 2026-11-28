"""Test whether a normalized weighted square could allocate its weights to balanced factors."""

import json
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from experiments.quotient_strip_farey import public_controls
from experiments.quotient_strip_global_squares import MODULUS, SQUARE, SUM24, scan, targets
from experiments.quotient_strip_width_holdout import WIDTHS, cohort


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-allocation.json'
BUDGETS = (0, 4, 32, None)


@dataclass(frozen=True)
class Candidate:
    block: int
    left: int
    right: int
    u: int
    v: int
    label: int
    disc: int
    scale: int
    reduced_disc: int


def height_allowed(n, lower, upper, a, b, z):
    """Range of a*x+b*N/x on [lower,upper], for z already at or above its minimum on x>0."""
    left = a*lower**2
    right = a*upper**2
    partner = b*n
    if left >= partner and left+partner > z*lower:
        return False
    if right <= partner and right+partner > z*upper:
        return False
    return left+partner >= z*lower or right+partner >= z*upper


def unitary_pairs(k, cache, work):
    if k not in cache:
        pairs = []
        work['divisor_table_square_roots'] += 1
        for a in range(1, isqrt(k)+1):
            b, rem = divmod(k,a)
            work['divisor_table_divmods'] += 1
            if not rem:
                work['unitary_gcds'] += 1
                if gcd(a,b) == 1:
                    pairs.append((a,b))
                    if a != b:
                        pairs.append((b,a))
        cache[k] = sorted(pairs)
    return cache[k]


def divisor_bounds(lower, upper, k, z, disc):
    # For an allocation z=a*p+b*q with p in the given interval, |2*a*p-z|=sqrt(disc).
    cap = 1 << ((disc.bit_length()+1)//2)
    return max(1, -((cap-z)//(2*upper))), min(k, (z+cap)//(2*lower))


def allocation_allowed(n, lower, upper, k, z, disc, budget, cache, work):
    if budget is None:
        for a,b in unitary_pairs(k, cache, work):
            work['height_checks'] += 1
            if height_allowed(n,lower,upper,a,b,z):
                return True
        return False
    start, stop = divisor_bounds(lower,upper,k,z,disc)
    work['allocation_bound_divisions'] += 2
    if stop < start:
        work['empty_weight_intervals'] += 1
        return False
    if stop-start+1 > budget:
        work['over_budget'] += 1
        return True
    for a in range(start,stop+1):
        b, rem = divmod(k,a)
        work['weight_divmods'] += 1
        if rem:
            continue
        work['unitary_gcds'] += 1
        if gcd(a,b) == 1:
            work['height_checks'] += 1
            if height_allowed(n,lower,upper,a,b,z):
                return True
    return False


def keep(n, lower, upper, row, budget, cache, work):
    k, z = row.u*row.v, row.label
    if z >= n or (budget is not None and row.scale == 1 and row.right >= lower):
        work['unfiltered_labels'] += 1
        return True
    if row.scale != 1:
        k, rem = divmod(k,row.scale**2)
        work['weight_content_divmods'] += 1
        if rem:
            work['nondividing_content_rejections'] += 1
            return False
        z //= row.scale
        work['label_scale_divisions'] += 1
    return allocation_allowed(n,lower,upper,k,z,row.reduced_disc,budget,cache,work)


def candidates(n, first_block):
    """Replay the common modular gates and content reduction once for all policies."""
    rows = []
    setup = Counter()
    for i,left,right,u,v,low,high in targets(n,setup):
        if i == 0:
            origin = left
        if i == first_block:
            early_setup = setup.copy()
        if left == right:
            # Singletons cost the same factor division in every policy.
            rows.append(Candidate(i,left,right,0,0,0,0,1,0))
            continue
        if low > high:
            continue
        product = u*v*n
        allowed = SUM24[product % 24]
        for z in range(low,high+1):
            disc = z*z-4*product
            if disc < 0 or not allowed[z % 24] or SQUARE[disc % MODULUS] == -1:
                continue
            content = gcd(z*z,product)
            scale = isqrt(content) if content > 1 else 1
            if scale*scale == content:
                reduced = disc//content if content > 1 else disc
                rows.append(Candidate(i,left,right,u,v,z,disc,scale,reduced))
    return origin, rows, early_setup, setup


def run(n, origin, rows, partner_cap, budget):
    work = Counter(range_square_roots=1, nondividing_content_rejections=0)
    lower, upper = origin, isqrt(n)
    if partner_cap is not None:
        lower = max(origin,-(-n//partner_cap))
        work['partner_bound_divisions'] += 1
    cache, squares, signals = {}, [], []
    first = None
    for row in rows:
        if row.left == row.right:
            if n % row.left == 0 and first is None:
                first = (row.block,None,[row.left,n//row.left],work.copy())
            continue
        if not keep(n,lower,upper,row,budget,cache,work):
            work['rejected'] += 1
            if row.right >= lower:
                work['rejected_at_or_after_lower'] += 1
            continue
        work['discriminant_square_roots'] += 1
        t = isqrt(row.reduced_disc)
        if t*t != row.reduced_disc:
            continue
        t *= row.scale
        if t*t != row.disc:
            raise ArithmeticError('Normalized root failed the original square equation')
        squares.append((row.block,row.u,row.v,row.label,row.disc))
        entries = (row.label-t,row.label+t) if t else (row.label,)
        for entry in entries:
            work['signal_gcds'] += 1
            factor = gcd(entry,n)
            if 1 < factor < n:
                mate,rem = divmod(n,factor)
                work['signal_pair_divisions'] += 1
                if rem:
                    raise ArithmeticError('Incorrect factor from the square')
                pair = sorted((factor,mate))
                signals.append((row.block,row.label,tuple(pair)))
                if first is None:
                    first = (row.block,row.label,pair,work.copy())
                break
    return work, first, squares, signals


def account(work, baseline, geometry):
    if (work['discriminant_square_roots']+work['rejected'] != baseline['discriminant_square_roots']
            or work['signal_gcds'] != baseline.get('signal_gcds',0)
            or work['signal_pair_divisions'] != baseline.get('signal_pair_divisions',0)):
        raise ArithmeticError('Candidate or factor counters disagree with the common baseline')
    out = work.copy()
    out['all_square_roots'] = (work['discriminant_square_roots']+work['range_square_roots']
                               +work['divisor_table_square_roots']+baseline.get('content_square_roots',0)
                               +geometry['schedule_band_square_roots'])
    out['all_gcds'] = baseline.get('content_gcds',0)+work['unitary_gcds']+work['signal_gcds']
    return out


def example(n, partner_cap, origin, rows):
    row = next(r for r in rows if r.label == 23672 and r.left == 2926)
    lower, upper = max(origin,-(-n//partner_cap)), isqrt(n)
    k, z = row.u*row.v//row.scale**2, row.label//row.scale
    work = Counter()
    accepted = keep(n,lower,upper,row,4,{},work)
    interval = divisor_bounds(lower,upper,k,z,row.reduced_disc)
    if accepted or interval != (2,2) or k % 2 != 1 or row.left < lower:
        raise ArithmeticError('Published rejection example changed')
    return dict(n=str(n), allowed_factors=[lower,upper], block=[row.left,row.right], weights=[row.u,row.v],
                label=row.label, scale=row.scale, reduced_multiplier=k, reduced_label=z,
                reduced_discriminant=row.reduced_disc, possible_weights=list(interval), work=work)


def group(products):
    common = {stage: Counter() for stage in ('first','complete')}
    options = {}
    control = None
    for n,p,q,partner_cap in products:
        full,first,squares,signals = scan(n,'sum_mod24_four_primes_content')
        _,raw_first,raw_squares,raw_signals = scan(n,'raw')
        if (raw_squares != squares or raw_signals != signals or raw_first is None or first is None
                or (raw_first['block'],raw_first['label']) != (first['block'],first['label'])):
            raise ArithmeticError('Common residue and content screens changed a raw signal')
        if first is None or first['factors'] != [p,q] or not (n==p*q and p<q<=2*p and q<=partner_cap):
            raise ArithmeticError('Input violates the promised interval or the control factorization')
        origin,rows,early_shape,shape = candidates(n,first['block'])
        cutoff = first['block'], first['label'] if first['label'] is not None else -1
        common['complete']['square_occurrences'] += len(squares)
        common['complete']['factor_occurrences'] += len(signals)
        common['first']['square_occurrences'] += sum((j,z) <= cutoff for j,_,_,z,_ in squares)
        common['first']['factor_occurrences'] += sum((j,z) <= cutoff for j,z,_ in signals)
        for stage,base,geometry in (('first',first['work'],early_shape),('complete',full,shape)):
            common[stage].update(base)
            common[stage].update(geometry)
            common[stage]['all_square_roots'] += (base['discriminant_square_roots']
                +base.get('content_square_roots',0)+geometry['schedule_band_square_roots'])
            common[stage]['all_gcds'] += base.get('content_gcds',0)+base.get('signal_gcds',0)
            # One content gcd is performed on every row that passed the modular screens.
            common[stage]['residue_only_discriminant_square_roots'] += base.get('content_gcds',0)
            common[stage]['residue_only_all_square_roots'] += base.get('content_gcds',0)+geometry['schedule_band_square_roots']
        for cap_name,cap in (('ordinary',None),('partner_cap',partner_cap)):
            for budget in BUDGETS:
                name = f'{cap_name}_{budget}' if budget is not None else f'{cap_name}_all_unitary'
                total,hit,observed,recovered = run(n,origin,rows,cap,budget)
                if (observed != squares or recovered != signals or hit is None
                        or hit[:3] != (first['block'],first['label'],first['factors'])):
                    raise ArithmeticError(f'{n}: {name} changed the sequence of squares or factors')
                summary = options.setdefault(name,dict(first=Counter(),complete=Counter()))
                summary['first'].update(account(hit[3],first['work'],early_shape))
                summary['complete'].update(account(total,full,shape))
        if n == 11673331:
            control = example(n,partner_cap,origin,rows)
    return dict(products=len(products),common=common,policies=options),control


def oracle():
    """Exhaustively check primitive and nonprimitive true rows using their actual integer coordinates."""
    count = Counter()
    for p,q in combinations((3,5,7,11,13,17,19,23,29),2):
        n = p*q
        for k in range(1,35):
            for z in range(isqrt(4*k*n-1)+1,n):
                disc = z*z-4*k*n
                root = isqrt(disc)
                if root*root != disc:
                    continue
                content = gcd(z*z,k*n)
                scale = gcd((z-root)//2,(z+root)//2)
                if content != scale*scale:
                    raise ArithmeticError('Incorrect content of a true square')
                if gcd(z*z,k) != 1:
                    count['nonprimitive_true_rows'] += 1
                    if k % content:
                        raise ArithmeticError('Full content of a true square failed to divide k')
                    row = Candidate(0,0,0,k,1,z,disc,scale,disc//content)
                    for budget in BUDGETS:
                        if not keep(n,p,p,row,budget,{},Counter()):
                            raise ArithmeticError('Content reduction discarded a true square')
                        count['nonprimitive_checks'] += 1
                    continue
                if not any(k % a == 0 and gcd(a,k//a) == 1 and a*p+(k//a)*q == z
                           for a in range(1,k+1)):
                    raise ArithmeticError('True square has no unitary allocation at the actual primes')
                count['primitive_true_rows'] += 1
                for lower,upper in ((p,p),(1,p),(p,q),(1,n)):
                    for budget in BUDGETS:
                        if not allocation_allowed(n,lower,upper,k,z,disc,budget,{},Counter()):
                            raise ArithmeticError('Range check rejected a true allocation')
                        count['range_checks'] += 1
    return count


def nondividing_control():
    """This single supplied label tests the content gate, independently of block selection."""
    n, k, z = 1537, 58, 1363
    disc = z*z-4*k*n
    content = gcd(z*z,k*n)
    scale = isqrt(content)
    if not SUM24[k*n % 24][z % 24] or SQUARE[disc % MODULUS] == -1 or scale*scale != content:
        raise ArithmeticError('Supplied control failed an earlier screen')
    row = Candidate(0,0,0,k,1,z,disc,scale,disc//content)
    work = Counter()
    if keep(n,29,29,row,None,{},work) or work['nondividing_content_rejections'] != 1:
        raise ArithmeticError('Expected the full content to rule out this square')
    factor = gcd(z,n)
    if not 1 < factor < n or n % factor:
        raise ArithmeticError('Nondividing content failed to expose a factor')
    return dict(n=str(n), multiplier=k, label=z, discriminant=disc, full_content=content,
                trace_gcd=factor, origin='Supplied independent arithmetic control')


def study():
    inputs = [(p*q,p,q,2**bits-1) for bits in WIDTHS for p,q in cohort(bits)]
    holdout,worked = group(inputs)
    if worked is None:
        raise ArithmeticError('Expected reference input among frozen width controls')
    groups = {'width_holdout':holdout}
    for name,row in public_controls().items():
        n = int(row['n'])
        p,q = sorted(map(int,row['factors']))
        groups[name],_ = group([(n,p,q,2**((n.bit_length()+1)//2)-1)])
    return dict(scope='Same ascending balanced blocks for all policies. Assume distinct primes p<q<=2p. In partner_cap policies the promised maximum q is 2^bits-1 from the published input widths. Known factors only check results. The entire ordered square and gcd transcripts and the first verified factor are checked against both the raw global search and its content-normalized version.',
                costs='Common costs include the exact sum-pair screen mod24, discriminant residues mod 5,7,11,13, full gcd content, and geometry. Policy rows report their additional work and surviving discriminant roots. all_square_roots includes content, discriminant, public range and divisor-table square roots; the separate sixth-root search is counted in common. all_gcds includes content, unitary and signal gcds. Fixed modular tables and independent verifier work are excluded. all_unitary caches the full set of ordered coprime divisor pairs per normalized multiplier. Bounded policies allow over-budget ranges and unscaled labels at or past the allowed lower endpoint.',
                oracle=oracle(),example=worked,nondividing_control=nondividing_control(),groups=groups)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Allocation-range measurements differ from the reviewed fixture')
    print('Verified allocation-range filters on 98 bounded products and the exhaustive small-square oracle.')
