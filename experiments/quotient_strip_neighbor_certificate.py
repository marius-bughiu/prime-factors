"""Check when two integer trace intervals certify a product from a modular solution."""

import json
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from random import Random
from typing import NamedTuple

from experiments.local_midpoint_lanes import is_prime


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-neighbor-certificate.json'
PRIMES = (1021, 65537)
WHEELS = (1, 2, 8)


class Direction(NamedTuple):
    a: int
    b: int
    u: int
    v: int


def products():
    primes = [p for p in range(3001, 12000, 2) if is_prime(p)]
    rng = Random(291731)
    pairs = []
    while len(pairs) < 40:
        p, q = sorted((rng.choice(primes), rng.choice(primes)))
        if p < q < 2*p and (p, q) not in pairs:
            pairs.append((p, q))
    return pairs


def schedule():
    centers = [Fraction(a, b) for b in range(1, 7) for a in range(b, 2*b+1) if gcd(a, b) == 1]
    parents = {}
    bins = []
    for i in range(32):
        low, high = Fraction(32+i, 32), Fraction(33+i, 32)
        middle = (low + high) / 2
        chosen = min(centers, key=lambda f: (abs(f-middle), f.numerator*f.denominator))
        a, b = chosen.as_integer_ratio()
        if chosen not in parents:
            u, v = 1, 0
            if b > 1:
                v = pow(a, -1, b)
                u = (a*v-1)//b
                u, v = min(((u, v), (a-u, b-v)), key=sum)
            parents[chosen] = Direction(a, b, u, v)
        bins.append((low, high, parents[chosen]))
    setup = dict(weight_gcds=sum(b+1 for b in range(1, 7)), midpoint_distances=len(bins)*len(centers),
                 parent_inverses=sum(d.b > 1 for d in parents.values()))
    return bins, setup


def factor_range(n, low, high):
    return (isqrt((n*high.denominator-1)//high.numerator)+1,
            isqrt(n*low.denominator//low.numerator))


def trace_range(n, a, b, low, high, work, name):
    """Rounded extrema of a*x+b*N/x on the closed real interval [low,high]."""
    work[name + '_intervals'] += 1
    if b == 0:
        return a*low, a*high
    left, right = a*low*low+b*n, a*high*high+b*n
    work[name + '_endpoint_divisions'] += 2
    upper = max(left//low, right//high)
    if a*low*low <= b*n <= a*high*high:
        work[name + '_interior_square_roots'] += 1
        return isqrt(4*a*b*n-1)+1, upper
    work[name + '_endpoint_divisions'] += 2
    return min(-(-left//low), -(-right//high)), upper


def product_bounds(k, s, zlo, zhi, wlo, whi):
    """Bound 4k*x*y=z²−(2k*w−s*z)² throughout the whole integer rectangle."""
    left, right = 2*k*wlo-s*zhi, 2*k*whi-s*zlo
    furthest = max(abs(left), abs(right))
    nearest = max(0, left, -right)
    return zlo*zlo-furthest*furthest, zhi*zhi-nearest*nearest


def shared_extrema(direction, zlo, zhi, wlo, whi, work):
    """On a positive rectangle the minimum is at a corner and the maximum on an outer edge."""
    a, b, u, v = direction
    k, t, s, det = a*b, u*v, a*v+b*u, a*v-b*u
    corners = [(det*(v*z-b*w), det*(a*w-u*z)) for z in (zlo, zhi) for w in (wlo, whi)]
    if min(min(x, y) for x, y in corners) <= 0:
        raise ArithmeticError('This positive-rectangle control requires positive reconstructed coordinates')
    work['shared_corner_products'] += 4
    work['shared_edge_maxima'] += 1+int(t > 0)
    minimum = min(x*y for x, y in corners)
    # Maximize the concave quadratic on z=zhi by taking its closest approach to zero gap.
    gap = max(0, 2*k*wlo-s*zhi, s*zhi-2*k*whi)
    maximum = Fraction(zhi*zhi-gap*gap, 4*k)
    if t:
        gap = max(0, 2*t*zlo-s*whi, s*whi-2*t*zhi)
        maximum = max(maximum, Fraction(whi*whi-gap*gap, 4*t))
    return minimum, maximum


def lifts(lo, hi, residue, modulus):
    return range(lo+(residue-lo)%modulus, hi+1, modulus)


def prepare(bins, prime):
    """The square table and direction coefficients are shared across all 40 inputs."""
    roots = {g*g%prime: g for g in range(prime//2+1)}
    coeffs = {}
    for direction in {row[2] for row in bins}:
        a, b, u, v = direction
        k = a*b
        det = a*v-b*u
        if abs(det) != 1 or gcd(2*k, prime) != 1:
            raise ArithmeticError('Invalid auxiliary modulus or direction determinant')
        e = a*a*pow(a*a, -1, b*b) if b > 1 else 0
        coeffs[direction] = (pow(2*k, -1, prime), 2*e-1, pow(2*k*k, -1, prime))
    return roots, coeffs


def local_table(direction, nmod, cache, work):
    key = (direction, nmod)
    if key not in cache:
        a, b, u, v = direction
        # Each odd x is its own inverse modulo 8.
        cache[key] = {((a*x+b*nmod*x)%8, (u*x+v*nmod*x)%8) for x in (1, 3, 5, 7)}
        work['local8_direction_tables'] += 1
        work['local8_pairs_inserted'] += 4
    return cache[key]


def scan_bin(n, direction, prime, table, coefficients, xlow, xhigh, zlo, zhi, wlo, whi, work):
    a, b, u, v = direction
    k, s, det = a*b, b*u+a*v, a*v-b*u
    winv, e, pinv = coefficients
    m = 2*k*k
    work['product_coprimality_checks'] += 1
    if gcd(n, 2*k*prime) != 1:
        raise ValueError('This control requires N coprime to 2*k*P')
    step, residue = (4, k+n) if k % 2 else (2, 1)
    sums, boxes, gaps = [], [], []
    for z in lifts(zlo, zhi, residue, step):
        work['aligned_label_gcds'] += 1
        if gcd(z, k) != 1:
            continue
        work['prime_root_lookups'] += 1
        disc = z*z-4*k*n
        d = table.get(disc%prime)
        if d is None:
            continue
        sums.append(z)
        # For k=1 the signed gap is z modulo 2.
        lifted = e*(z-2*k*n*pow(z, -1, k))%m if k > 1 else z%2
        work['crt_label_inverses'] += int(k > 1)
        for root in ((d, -d) if d else (0,)):
            work['signed_prime_roots'] += 1
            rw = (s*z-det*root)*winv%prime
            for w in lifts(wlo, whi, rw, prime):
                boxes.append((z, w, det*(v*z-b*w), det*(a*w-u*z)))
            rg = lifted+m*((root-lifted)*pinv%prime)
            for g in lifts(2*a*xlow-z, 2*a*xhigh-z, rg, m*prime):
                x, xr = divmod(z+g, 2*a)
                y, yr = divmod(z-g, 2*b)
                if xr or yr:
                    raise ArithmeticError('Signed CRT gap did not reconstruct integral coordinates')
                gaps.append((z, g, x, y))
    return sums, boxes, gaps


def verify_lifts(n, direction, prime, ranges, bounds, boxes, gaps):
    """Enumerate the same false and genuine lifts directly with integer products."""
    a, b, u, v = direction
    k, det = a*b, a*v-b*u
    xlow, xhigh, zlo, zhi, wlo, whi = ranges
    bottom, top, minimum, maximum = bounds
    num, den = maximum.as_integer_ratio()
    expected_boxes, expected_gaps = set(), set()
    for z in range(zlo, zhi+1):
        aligned = (z-k-n)%4 == 0 if k%2 else z%2 == 1
        admitted = aligned and gcd(z, k) == 1
        for w in range(wlo, whi+1):
            x, y = det*(v*z-b*w), det*(a*w-u*z)
            xy = x*y
            if not (bottom <= 4*k*xy <= top and minimum <= xy and xy*den <= num):
                raise ArithmeticError('Integer box point escaped the defect bound')
            if admitted and (xy-n)%prime == 0:
                expected_boxes.add((z, w, x, y))
        if not admitted:
            continue
        for x in range(xlow, xhigh+1):
            y, remainder = divmod(z-a*x, b)
            if not remainder and (x*y-n)%(k*prime) == 0:
                expected_gaps.add((z, a*x-b*y, x, y))
    if set(boxes) != expected_boxes or set(gaps) != expected_gaps:
        raise ArithmeticError('Sparse modular reader disagrees with exhaustive coordinate enumeration')


def evaluate(n, bins, prime, table, coefficients, cache, work, modes, witnesses):
    found = set()
    for low, high, direction in bins:
        a, b, u, v = direction
        k = a*b
        xlow, xhigh = factor_range(n, low, high)
        work['factor_endpoint_square_roots'] += 2
        work['factor_endpoint_divisions'] += 2
        zlo, zhi = trace_range(n, a, b, xlow, xhigh, work, 'primary')
        # Independent coordinate-by-coordinate truth, charged only to the verifier.
        expected = {x for x in range(xlow, xhigh+1) if n%x == 0}
        work['oracle_trial_divisions'] += max(0, xhigh-xlow+1)
        if zlo > zhi:
            if expected:
                raise ArithmeticError('Primary range lost a divisor')
            continue
        wlo, whi = trace_range(n, u, v, xlow, xhigh, work, 'neighbor')
        bottom, top = product_bounds(k, a*v+b*u, zlo, zhi, wlo, whi)
        minimum, maximum = shared_extrema(direction, zlo, zhi, wlo, whi, work)
        if 4*k*minimum < bottom or 4*k*maximum > top:
            raise ArithmeticError('Shared extrema exceed the separate range bounds')
        sums, boxes, gaps = scan_bin(n, direction, prime, table, coefficients[direction],
                                    xlow, xhigh, zlo, zhi, wlo, whi, work)
        verify_lifts(n, direction, prime, (xlow, xhigh, zlo, zhi, wlo, whi),
                     (bottom, top, minimum, maximum), boxes, gaps)
        work.update(integer_labels=zhi-zlo+1, prime_labels=len(sums))
        for _, g, x, y in gaps:
            if x*y == n:
                sign = 'positive' if g > 0 else 'negative' if g < 0 else 'zero'
                work[sign + '_true_signed_gaps'] += 1
        local = local_table(direction, n%8, cache, work) if boxes else set()
        for wheel in WHEELS:
            counts = modes[str(wheel)]
            exact = bottom > 4*k*(n-wheel*prime) and top < 4*k*(n+wheel*prime)
            shared = n-wheel*prime < minimum and maximum < n+wheel*prime
            if wheel == 1:
                rectangle, line = boxes, gaps
            elif wheel == 2:
                rectangle = [row for row in boxes if (row[1]-u-v)%2 == 0]
                line = [row for row in gaps if row[2]%2 and row[3]%2]
            else:
                rectangle = [row for row in boxes if (row[0]%8, row[1]%8) in local]
                line = [row for row in gaps if (row[2]%8)*(row[3]%8)%8 == n%8]
            both = [row for row in line if wlo <= u*row[2]+v*row[3] <= whi]
            counts.update(rectangle_wheel_checks=len(boxes) if wheel > 1 else 0,
                          line_wheel_checks=len(gaps) if wheel > 1 else 0,
                          certified_boxes=int(exact), certified_nonempty_boxes=int(exact and bool(rectangle)),
                          shared_certified_boxes=int(shared),
                          shared_certified_nonempty_boxes=int(shared and bool(rectangle)),
                          rectangle_products=len(rectangle), line_gap_squares=len(line),
                          line_plus_neighbor_band_checks=len(line), line_plus_neighbor_gap_squares=len(both))
            xy = {x for _, _, x, y in rectangle if x*y == n and xlow <= x <= xhigh}
            for _, _, x, y in rectangle:
                if (x*y-n)%(prime*wheel) or (shared and x*y != n):
                    raise ArithmeticError('Rectangle product certificate failed')
            for candidates in (line, both):
                from_gaps = {x for z, g, x, y in candidates if g*g == z*z-4*k*n}
                if from_gaps != expected:
                    raise ArithmeticError('Signed-gap search disagrees with trial division')
            if xy != expected:
                raise ArithmeticError('Neighbor rectangle disagrees with trial division')
            found.update(xy)
        if (n, low, prime) in ((74346719, Fraction(41, 32), 65537),
                               (102234593, Fraction(23, 16), 1021),
                               (125102401, Fraction(35, 32), 65537)):
            witnesses[str(n)] = dict(prime=prime, ratio=[str(low), str(high)], direction=list(direction),
                x=[xlow, xhigh], z=[zlo, zhi], w=[wlo, whi], scaled_xy_bounds=[bottom, top, 4*k],
                shared_product_extrema=[str(minimum), str(maximum)],
                prime_labels=sums, rectangle_z_w_x_y=[list(row) for row in boxes],
                line_z_gap_x_y_neighbor_product_defect=[
                    [z, g, x, y, u*x+v*y, x*y-n] for z, g, x, y in gaps])
    return found


def study():
    pairs = products()
    bins, grid_setup = schedule()
    directions = {d for _, _, d in bins}
    nonintegral = sum(d.b > 1 for d in directions)
    results, witnesses = {}, {}
    for prime in PRIMES:
        if not is_prime(prime):
            raise ArithmeticError('Auxiliary modulus must be prime')
        table, coefficients = prepare(bins, prime)
        work = Counter()
        modes = {str(m): Counter() for m in WHEELS}
        cache = {}
        for p, q in pairs:
            if evaluate(p*q, bins, prime, table, coefficients, cache, work, modes, witnesses) != {p}:
                raise ArithmeticError('Synthetic factor check failed')
        results[str(prime)] = dict(
            setup=dict(prime_table_squares=prime//2+1, direction_pairs=len(directions),
                       rectangle_direction_inverses=len(directions),
                       line_direction_inverses=len(directions)+nonintegral),
            scan=dict(work), wheel=modes)
    return dict(
        selection='40 unique pairs from ascending primes in [3001,12000), sampled with Random(291731); accept p<q<2p.',
        schedule='32 closed equal bins in [1,2]; nearest midpoint fraction with denominator at most 6, ties by smallest ab. Choose the parent of smaller u+v; use (1,0) for integers.',
        bounds='The first certificate ranges z and the gap separately. The shared rectangle uses four corner products and one or two clamped quadratic maxima along its outer edges; the independent replay checks every integer point.',
        wheel='For wheel 2 the second trace must have parity u+v. Wheel 8 allows only the trace pairs from x in {1,3,5,7}, y=N*x mod 8. For the one-line CRT both filters check the reconstructed coordinates modulo the same wheel. Strict rectangle defect bounds use the modulus times the wheel.',
        costs='Full scan per modulus. Both readers use the same labels and both prime-root signs. Each signed root costs one neighbor projection or one CRT merge. Only the rectangle and line-plus-neighbor need the second interval. Each wheel is a separate alternative. Independent trial division and verification checks are excluded from solver probes.',
        product_widths=dict(sorted(Counter(str((p*q).bit_length()) for p, q in pairs).items())),
        bins=len(bins), schedule_setup=grid_setup,
        expected_factors={str(p*q): [str(p), str(q)] for p, q in pairs},
        moduli=results, examples=witnesses)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Neighbor rectangle or signed-gap census differs from the fixture')
    print('Verified both signed-gap and neighbor rectangle scans on 40 synthetic products.')
