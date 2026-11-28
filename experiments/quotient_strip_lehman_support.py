"""Compare dense and streaming selection of balanced primitive Lehman multipliers."""

import heapq
import json
from collections import Counter
from itertools import combinations, count
from math import gcd, isqrt
from pathlib import Path

from experiments.quotient_strip_farey import public_controls
from experiments.quotient_strip_global_squares import MODULUS, SQUARE, SUM24, lehman_first
from experiments.quotient_strip_width_holdout import WIDTHS, cohort


FIXTURE = Path(__file__).resolve().parents[1]/'benchmarks/quotient-strip-lehman-support.json'
SCREENS = ('balanced', 'ordinary_gap', 'width_gap')
SOLVERS = ('dense', 'heap')


def cube_root(n, work):
    root = 0
    for bit in reversed(range((n.bit_length()+2)//3)):
        trial = root + (1 << bit)
        work['cube_root_power_comparisons'] += 1
        if trial**3 <= n:
            root = trial
    return root


def public_gap(n, r, partner_cap, screen, work):
    """For p >= L, ap-bq is bounded below by aL-b*floor(N/L)."""
    lower = isqrt((n-1)//2)+1
    work['factor_interval_square_roots'] += 1
    work['factor_interval_halvings'] += 1
    if r+1 >= lower:
        raise ValueError('The public lower bound must exceed the uniform discriminant-root bound')
    if screen == 'balanced':
        return None
    if screen == 'width_gap':
        lower = max(lower,-(-n//partner_cap))
        work['partner_cap_divisions'] += 1
    work['upper_partner_divisions'] += 1
    return lower, n//lower, r+1


def dense_columns(r, gap, work):
    # The last b written is the greatest b <= sqrt(k), hence gives the smallest a.
    closest = [None]*(r+1)
    work['table_slots'] += len(closest)
    work['support_square_roots'] += 1
    for b in range(1,isqrt(r)+1):
        work['row_endpoint_divisions'] += 1
        for a in range(b,min(2*b,r//b)+1):
            work['allocation_gcds'] += 1
            if gcd(a,b) == 1:
                closest[a*b] = (a,b)
                work['table_writes'] += 1
    for k in range(1,r+1):
        work['table_reads'] += 1
        pair = closest[k]
        if pair is None:
            continue
        if gap:
            a,b = pair
            lower,upper,width = gap
            work['column_gap_checks'] += 1
            if a*lower-b*upper > width:
                continue
        yield k


def heap_columns(r, gap, work, *, grouped=False):
    """Merge increasing coprime rows, opening each only when its first product is due."""
    heap = []
    next_b = 1
    first_product = 1
    while heap or first_product <= r:
        while first_product <= r and (not heap or first_product <= heap[0][0]):
            b = next_b
            a = 1 if b == 1 else b+1
            last = min(2*b,r//b)
            work['opened_rows'] += 1
            work['row_endpoint_divisions'] += 1
            if gap:
                lower,upper,width = gap
                last = min(last,(b*upper+width)//lower)
                work['row_gap_divisions'] += 1
            if a <= last:
                heapq.heappush(heap,(first_product,a,b,last))
                work['heap_pushes'] += 1
            next_b += 1
            first_product = next_b*(next_b+1)
        if not heap:
            continue
        work['peak_heap_entries'] = max(work['peak_heap_entries'],len(heap))
        k = heap[0][0]
        equal = []
        while heap and heap[0][0] == k:
            equal.append(heapq.heappop(heap))
        work['heap_pops'] += len(equal)
        work['duplicate_products'] += len(equal)-1
        yield (k,equal) if grouped else k
        # A caller that found the factor avoids preparing these successors.
        for _,a,b,last in equal:
            for candidate in range(a+1,last+1):
                work['allocation_gcds'] += 1
                if gcd(candidate,b) == 1:
                    heapq.heappush(heap,(candidate*b,candidate,b,last))
                    work['heap_pushes'] += 1
                    break


def integer_radius_levels(n, r):
    """Return the two squared integer gap bounds and the last k using the larger one."""
    s = r+1
    t = r if n >= r*r*s else r-1
    lower, upper = t*t, (t+1)**2
    slack = s*upper-n
    return lower, upper, n//(16*s*slack)


def first_split(n, partner_cap, screen, solver, *, primitive_sum=False, root_reader=None,
                one_endpoint=False):
    """An optional primitive-gap reader is prepared lazily on the first surviving label."""
    work = Counter()
    r = cube_root(n,work)
    gap = public_gap(n,r,partner_cap,screen,work)
    if one_endpoint:
        smaller, larger, cutoff = integer_radius_levels(n,r)
        work.update(radius_setup_squares=3, radius_setup_products=3,
                    radius_setup_divisions=1, radius_setup_comparisons=1)
    if root_reader is not None and (solver != 'heap' or not primitive_sum):
        raise ValueError('An allocation-aware root reader requires the heap and coprime sums')
    columns = (dense_columns(r,gap,work) if solver == 'dense'
               else heap_columns(r,gap,work,grouped=root_reader is not None))
    for column in columns:
        k = column if root_reader is None else column[0]
        read = None
        product = k*n
        rad = 4*product
        lo = isqrt(rad-1)+1
        work['multipliers'] += 1
        step, residue = (4,k+n) if k%2 else (2,1)
        start = lo+(residue-lo)%step
        work['congruence_alignments'] += 1
        if one_endpoint:
            work['endpoint_square_roots'] += 1
            work['radius_level_comparisons'] += 1
            bound = larger if k <= cutoff else smaller
            labels = count(start,step)
        else:
            denominator = 8*k*(r+1)
            hi = isqrt(rad*(denominator+1)**2)//denominator
            work['endpoint_square_roots'] += 2
            work['endpoint_divisions'] += 1
            if start > hi:
                continue
            labels = range(start,hi+1,step)
        accepted = None
        for z in labels:
            disc = z*z-rad
            if one_endpoint:
                work['gap_bound_comparisons'] += 1
                if disc > bound:
                    break
            if accepted is None:
                accepted = SUM24[product%24]
                work['product_mod24_lookups'] += 1
            work['allowed_candidates'] += 1
            work['sum_mod24_tests'] += 1
            if not accepted[z%24]:
                continue
            work['packed_four_prime_tests'] += 1
            if SQUARE[disc%MODULUS] == -1:
                continue
            if primitive_sum and k > 1:
                work['sum_multiplier_gcds'] += 1
                if gcd(z,k) != 1:
                    work['sum_multiplier_rejections'] += 1
                    continue
            if root_reader is None:
                work['discriminant_square_roots'] += 1
                d = isqrt(disc)
                if d*d != disc:
                    continue
            else:
                if read is None:
                    pairs = ((a,b) for _,a,b,_ in column[1])
                    read = root_reader(product,k,pairs,work)
                d = read(z,disc)
                if d is None:
                    continue
            for entry in (z-d,z+d):
                work['signal_gcds'] += 1
                factor = gcd(entry,n)
                if 1 < factor < n:
                    other,rem = divmod(n,factor)
                    work['signal_pair_divisions'] += 1
                    if rem or factor*other != n:
                        raise ArithmeticError('Gcd split failed product check')
                    hit = dict(multiplier=k,label=z,root=d,factors=sorted((factor,other)))
                    return r,hit,work
    raise ArithmeticError('No verified split in the permitted multiplier range')


def verify_allocation(n, p, q, r, hit):
    """Use certified primes only after the search, to check its winning allocation."""
    k,z,d = hit['multiplier'],hit['label'],hit['root']
    left,right = (z-d)//2,(z+d)//2
    if left % p:
        left,right = right,left
    a,ap = divmod(left,p)
    b,bq = divmod(right,q)
    if (ap or bq or a*b != k or not b <= a <= 2*b or gcd(a,b) != 1
            or a*p+b*q != z or d != abs(a*p-b*q) or d > r+1 or z*z-d*d != 4*k*n):
        raise ArithmeticError('Winning square disagrees with its balanced primitive allocation')
    return [a,b]


def compare(products):
    totals = {}
    records = []
    for n,p,q,cap in products:
        limit,expected,baseline = lehman_first(n,'sum_mod24_four_primes')
        if expected['factors'] != [p,q] or p*q != n or not (p < q <= 2*p and q <= cap):
            raise ArithmeticError('Published product or its promised factor interval changed')
        totals.setdefault('ascending',Counter()).update(baseline)
        row = dict(n=str(n), factors=[str(p),str(q)], allocation=verify_allocation(n,p,q,limit,expected),
                   first=[expected[key] for key in ('multiplier','label','root')],
                   columns={'ascending':[baseline['multipliers'],baseline['allowed_candidates'],
                                         baseline['discriminant_square_roots']]})
        for screen in SCREENS:
            for solver in SOLVERS:
                r,hit,work = first_split(n,cap,screen,solver)
                if r != limit or hit != expected:
                    raise ArithmeticError(f'{n}: {solver}/{screen} changed the first split')
                measured = [work['multipliers'],work['allowed_candidates'],work['discriminant_square_roots']]
                if solver == 'dense':
                    row['columns'][screen] = measured
                elif row['columns'][screen] != measured:
                    raise ArithmeticError('Dense and streaming schedules disagree on candidate counts')
                out = totals.setdefault(f'{solver}_{screen}',Counter())
                # Peak storage is the largest single-input heap, independent of cohort size.
                peak = work.pop('peak_heap_entries',0)
                if peak:
                    out['peak_heap_entries'] = max(out['peak_heap_entries'],peak)
                out.update(work)
        records.append(row)
    return dict(products=len(products), totals=totals, records=records)


def oracle():
    """Compare both enumerators with all divisors, independently of any factor search."""
    count = Counter()
    for limit in (1,2,3,12,36,55,144,512):
        rows,live = row_counts(limit)
        actual = [b for b in range(1,limit+1) if b == 1 or b*(b+1) <= limit]
        pending = [b for b in actual if b > 1 and b*(b+1) <= limit//2 < b*(2*b-1) <= limit]
        if rows != len(actual) or live != len(pending):
            raise ArithmeticError('Closed row-count formulas disagree with enumerated endpoints')
        count['row_count_controls'] += 1
        for gap in (None,(9,10,1),(10,17,5),(100,101,12)):
            expected = []
            for k in range(1,limit+1):
                allowed = False
                for b in range(1,k+1):
                    a,rem = divmod(k,b)
                    if rem or gcd(a,b) != 1 or not b <= a <= 2*b:
                        continue
                    if gap is None or a*gap[0]-b*gap[1] <= gap[2]:
                        allowed = True
                if allowed:
                    expected.append(k)
            for enumerator in (dense_columns,heap_columns):
                actual = list(enumerator(limit,gap,Counter()))
                if actual != expected:
                    raise ArithmeticError('Stream missed, repeated or misordered a supported product')
            count['support_lists'] += 1
            count['checked_columns'] += limit
    primes = (29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
    for p,q in combinations(primes,2):
        if q > 2*p:
            continue
        n = p*q
        cap = 2**q.bit_length()-1
        _,baseline,_ = lehman_first(n,'sum_mod24_four_primes')
        for screen in SCREENS:
            _,hit,_ = first_split(n,cap,screen,'heap')
            if hit != baseline or hit['factors'] != [p,q]:
                raise ArithmeticError('Small first-split oracle disagrees')
        count['small_balanced_products'] += 1
    return count


def later_square():
    """A later genuine split which the primitive support deliberately removes."""
    n, k, z, d = 899, 9, 180, 6
    r,hit,_ = lehman_first(n,'sum_mod24_four_primes')
    den = 8*k*(r+1)
    if not (k <= r and z*z-d*d == 4*k*n and z*z*den**2 <= 4*k*n*(den+1)**2
            and (z-k-1)%2 == 0 and (z-k-n)%4 == 0 and 1 < gcd(z-d,n) < n
            and k not in set(heap_columns(r,None,Counter())) and hit['multiplier'] < k):
        raise ArithmeticError('Expected a later scaled square omitted by the support restriction')
    return dict(n=str(n),factors=['29','31'],first=[hit['multiplier'],hit['label'],hit['root']],
                excluded_later_square=[k,z,d])


def row_counts(r):
    # Row 1 starts at 1. Each b > 1 starts at b*(b+1).
    rows = max(1,(isqrt(4*r+1)-1)//2)
    # In a full balanced stream these rows are already open at floor(r/2)
    # and still own the coprime entry a=2*b-1 strictly after that point.
    midpoint = r//2
    opened = (isqrt(1+4*midpoint)-1)//2
    finished = (1+isqrt(1+8*midpoint))//4
    return rows, max(0,opened-max(1,finished))


def size_bound(n):
    r = cube_root(n,Counter())
    rows,live = row_counts(r)
    return dict(limit_decimal=str(r), possible_rows_decimal=str(rows), possible_rows_bits=rows.bit_length(),
                full_balanced_midpoint_live_rows_lower_bound=str(live))


def study():
    groups = {}
    for bits in WIDTHS:
        groups[f'{2*bits}_bit_holdout'] = compare([(p*q,p,q,2**bits-1) for p,q in cohort(bits)])
    for name,control in public_controls().items():
        n = int(control['n'])
        p,q = sorted(map(int,control['factors']))
        groups[name] = compare([(n,p,q,2**((n.bit_length()+1)//2)-1)])
    holdout_totals = {}
    for method in groups['24_bit_holdout']['totals']:
        total = Counter()
        peak = 0
        for bits in WIDTHS:
            counts = groups[f'{2*bits}_bit_holdout']['totals'][method]
            total.update(counts)
            peak = max(peak,counts.get('peak_heap_entries',0))
        if peak:
            total['peak_heap_entries'] = peak
        holdout_totals[method] = total
    return dict(
        scope='First proper gcd in the classical ascending-k Lehman window, with the same exact modulo-24 pair gate and four odd-prime square tests. The comparison checks the full first (k,z,d) and recovered pair; later squares may differ. Only N and the stated public upper bound for q enter a solver. Both methods assume distinct primes p<q<=2p, with r+1<ceil(sqrt(N/2)); no small-factor trial division.',
        enumeration='The dense table records the nearest coprime allocation b<=a<=2b at each product. The heap merges eligible products in increasing order, deduplicating them and opening row b>1 only when b*(b+1) is due. A gap screen uses a*L-b*floor(N/L)<=r+1. ordinary_gap uses L=ceil(sqrt(N/2)); width_gap additionally uses ceil(N/partner_cap). Row clipping in the heap is equivalent to the dense nearest-pair test.',
        costs='Counters include setup work through the winning label. Per-input columns report [multipliers, allowed labels, discriminant roots]. Peak heap entries are the largest single-input occurrence. A fresh dense table is filled through r even if the first factor is earlier. The first row entry is coprime by construction in the stream. Fixed modular table construction and independent verification are excluded. No timing or full-width search is performed.',
        oracle=oracle(), later_square=later_square(),
        full_width_size=dict(low=size_bound(2**2047),high=size_bound(2**2048-1),
            interpretation='Possible rows count distinct b in a full balanced sweep. The midpoint lower bound counts simultaneously open rows with b*(b+1)<=floor(r/2)<b*(2*b-1)<=r. This storage bound concerns a complete balanced stream without the extra width guard or an early stop.'),
        holdout_totals=holdout_totals, groups=groups)


if __name__=='__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Lehman support comparison differs from the reviewed fixture')
    print('Verified matched first Lehman splits and dense/streaming support on 98 published products.')
