"""Finite conditional bounds for tilted rows with many degenerate primes.

All upper bounds are rounded outward by integer arithmetic. The only analytic
input is the explicit interval Pólya–Vinogradov inequality used in
PrimeFactors.TwoCharacterWindow. Neither factors of N nor rows are inputs.
"""
from math import isqrt, prod

from experiments.sieve_forecast import coefficients, primes_through


def up(a, b):
    return (a+b-1)//b


def root_up(a, b, power):
    """Least integer x with b*x^power >= a."""
    if a == 0:
        return 0
    lo, hi = 0, 1 << up(up(a, b).bit_length(), power)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if b*mid**power < a:
            lo = mid
        else:
            hi = mid
    return hi


def _oriented_tails(primes, selected, weights, factors, full, denominator, phi, prefixes):
    """Split the SAME rounded expansion into clean and exceptional terms.

    At a strict comparison on a clean prefix, negating labels loses one
    of the two signs. Include all lifts of ties. Minimize over proofs of
    the bound, never changing the descending order used by the search.
    """
    cap = (phi + 2**len(primes))//2
    bounds = [min(cap, up(sum(full[j:]), denominator)) for j in range(len(full))]
    for n in range(1, prefixes+1):
        test = set(primes[-n:])
        ties = 2**n * prod(p-1 for p in primes[:-n])
        clean = [0]*len(full)
        for i, factor in enumerate(factors):
            def local(p):
                keep, failed = weights[p][i]
                return keep, 0 if p in test else failed
            counts = coefficients(primes, set(selected), local)
            clean = [x+factor*y for x,y in zip(clean,counts)]
        # full-clean is exactly the sum of terms with a bad prefix prime.
        # Subtracting separately rounded upper bounds would be unsafe.
        assert all(0 <= c <= f for c,f in zip(clean,full))
        doubled = [2*f-c for f,c in zip(full,clean)]
        bounds = [min(b, ties + up(sum(doubled[j:]), 2*denominator))
                  for j,b in enumerate(bounds)]
    return dict(enumerate(bounds))


def hexagon_spans(b):
    """Widths in t, scaled by 63*b/R. Integer slices are open on the left."""
    return [1512 + min(252*b, 336*(b-i-1)) + min(252*b, 432*(b-i))
            for i in range(b)]


def outer_spans(b, k, j, bins):
    """Cover gauge > 48*j*R/bins in b slices. Heights in R/(den*b)."""
    if not (b > 0 and k > 0 and 0 <= j < bins):
        raise ValueError('invalid outer shell')
    d = k*(8*k-1)*(8*k+1)
    den = d*bins

    def edge(i, level, sign):
        return 24*i*den + sign*min(4*b*level*(d//k),
                                    48*(b*level-i*bins)*(d//(8*k+sign)))

    spans, boxes = [], 0
    for i in range(b):
        lo, hi = edge(i,bins,-1), edge(i+1,bins,1)
        left, right = edge(i+1,j,-1), edge(i,j,1)
        assert lo <= left and right <= hi
        spans.append(hi-lo-max(0,right-left))
        boxes += 1+(left < right)
    return spans, den, boxes


def family_terms(K, R, slices, smooth, *, phases=False, stretch=1, outer=None):
    """Price the primitive classes gcd(a,6) separately before orientation."""
    b, h = slices, smooth
    if phases and h < 3:
        raise ValueError('the mixed sixth-root bound needs smoothing denominator >= 3')
    boxes = b
    if outer is not None:
        if not phases:
            raise ValueError('shells require phase bounds')
        spans, den, boxes = outer_spans(b, stretch, *outer)
    elif stretch == 1:
        spans, den = hexagon_spans(b), 63
    else:
        # Every slice has vertical width R*(24/b+8/stretch).
        spans, den = [24*stretch+8*b]*b, stretch
    terms = []
    for g in (1, 2, 3, 6):
        Q = up(K*R*sum(spans), 36*g*den*b*b)
        Q = up(Q*(h+1)**2, h*h)
        # With phases the four error coefficients are 2, 2, 3/2 and 3.
        C = (up({1: 4, 2: 4, 3: 3, 6: 6}[g]*boxes*(h+1), 2) if phases
             else 4*g*b*(h+1))
        terms.append((Q,C))
    if outer is None:
        # Count prefix excesses once each, at the widest slice.
        endpoint = up((12*K*den*b+R*spans[0])*(h+1)**2, 9*den*b*h*h)
    else:
        # Charge both y endpoints and a separate x excess in each slice.
        endpoint = up((32*K*den*b+5*R*sum(spans))*(h+1)**2, 12*den*b*h*h)
    return tuple(terms), endpoint


def family_factors(K, R, slices, smooth, R0, *, phases=False, stretch=1, outer=None):
    terms, endpoint = family_terms(K, R, slices, smooth, phases=phases, stretch=stretch, outer=outer)
    area = prefix = small = 0
    for Q,C in terms:
        area += 16*Q
        prefix += root_up(129**7*C*Q**6, 64**7, 7)
        small += root_up(C*R0*Q, 1, 2)
    return area, prefix, small, endpoint


def forecast(endpoint=307, first=19, *, compress=True, extra=1, slices=16, smooth=0,
             tight=False, clip=False, unordered=False, prefixes=8, hexagon=False,
             primitive=False, parity=False, omit=(), families=False, phases=False, stretch=1, outer=None):
    """tails[j] bounds rows with at least j degeneracies after optional merging.

    extra=1705 with endpoint=293 reproduces the older tilted modulus. Each
    repeated prime is still used just once in a character. We charge every
    additional lift and omit image merging at those primes.

    A positive integer smooth replaces the external interval estimate by
    a wider box convolution and the elementary Jacobi second moment.
    The tight variant uses both bounds on the omitted product at once.
    Clipping replaces six prime-plus-one factors by 128 in that variant.
    Unordered rows use the two-sided envelope and descending CRT order.
    In this mode tails[0] includes the orbit bound and phi still counts
    ALL units. Set prefixes=0 to skip the extra sign argument.
    The hexagon uses Gauss reduction and decreasing bounds per slice.
    For its primitive lattice vectors we can omit fixed points at failed
    primes and optionally separate even from odd first weights.
    The families variant groups primitive weights by their gcd with 6,
    with tight interpolation and clipping, instead of using parity.
    With phases we evaluate the quotient restriction on the original
    coordinates by fourth and sixth roots of unity.
    Stretch k>1 prices the public range 2*k*(P^2-N) <= P^2. The
    vertical slice cover and failure tails are recomputed for each k.
    For the 311 cutoff remove two interior primes before any calculations.
    """
    primes = primes_through(endpoint)[2:]
    if omit or endpoint == 311:
        if (endpoint != 311 or len(omit) != 2 or len(set(omit)) != 2
                or not set(omit).issubset(primes[:-1]) or not (hexagon and smooth)):
            raise ValueError('the 311 comparison removes two interior primes with smoothed hexagon rows')
        primes = [p for p in primes if p not in omit]
    selected = [p for p in primes if p >= first]
    if not selected or primes[-1] != endpoint or slices < 1:
        raise ValueError('need an odd prime endpoint >=5, a nonempty selection and slices>=1')
    radical = prod(primes)
    if extra < 1 or radical % extra or (extra != 1 and (endpoint, extra) != (293, 1705)):
        raise ValueError('use a squarefree modulus or the certified repeated-prime variant')
    if radical > 2**406:
        raise ValueError('the uniform character bound uses at most 406 bits in the exponent')
    if clip and (not tight or endpoint not in (307,311)):
        raise ValueError('clipping requires tight interpolation and a supported cutoff')
    m, phi = extra*radical, extra*prod(p-1 for p in primes)
    P = 2**1024
    if hexagon and not unordered:
        raise ValueError('hexagon requires unordered rows')
    if (primitive or parity) and not (hexagon and compress and smooth):
        raise ValueError('primitive estimates require smoothed, merged hexagon rows')
    if not isinstance(stretch, int) or stretch < 1 or (stretch > 1 and not phases):
        raise ValueError('stretch > 1 requires phase bounds')
    if outer is not None and not phases:
        raise ValueError('shells require phase bounds')
    if phases and not families:
        raise ValueError('phase bounds require the four primitive families')
    if families and not (primitive and clip and not parity):
        raise ValueError('four families require clipped primitive rows without parity splitting')
    if unordered:
        if extra != 1 or endpoint not in (307,311) or not 0 <= prefixes <= len(primes):
            raise ValueError('use a comparison prefix of a supported squarefree modulus')
        if hexagon:
            from experiments.tilted_hexagon import extent, parameters
            if stretch == 1:
                R, _, H = parameters(m, P)
            else:
                R, _, H = extent(m, P, P*P-P*P//(2*stretch), stretch)
            K = 24*R
        else:
            from experiments.tilted_unordered import parameters
            K, _, H = parameters(m, P)
    else:
        K = 21*2**203 if extra != 1 else isqrt(36000*m//293)
        D, E = P-(707*P//1000), 12*m*P//(K+1)
        L = 24*m*m
        W = (K*D+E)**2//(4*K*P*L)
        H = (W+1)//2+1
    if not 0 < K < radical:
        raise ValueError('the coefficient cap must be strictly below the radical')
    if extra != 1:
        assert H <= 11*2**402
        H = 11*2**402
    if not isinstance(smooth, int) or smooth < 0:
        raise ValueError('smoothing denominator must be a nonnegative integer')
    R0 = prod(p+1 for p in primes if p < 128)
    if families:
        factors = family_factors(K, R, slices, smooth, R0, phases=phases, stretch=stretch, outer=outer)
    else:
        if parity:
            # In units of 1/48 the successive lengths are charged 4,2,4,2,...
            # Their prefix excess above 3 per entry is at most one. After
            # swapping the assigned divisors it costs one initial width / 48.
            spans = hexagon_spans(slices)
            Q = up(K*R*sum(spans), 16*63*slices**2)
        elif hexagon:
            # Prefix domination on abscissae and decreasing slice widths.
            Q = up(K*R*sum(hexagon_spans(slices)), 12*63*slices**2)
        else:
            Q = up(K*(K*(K+1)+24*m*slices), 12*slices*(K+1))
        if smooth:
            Q = up(Q*(smooth+1)**2, smooth**2)
            if parity:
                den = 48*63*slices
                endpoint_bound = up((den*K+R*spans[0])*(smooth+1)**2, den*smooth**2)
                C = 18*slices*(smooth+1)
            else:
                endpoint_bound = up(K*(smooth+1)**2, smooth**2)
                C = 12*slices*(smooth+1)
        else:
            endpoint_bound = K
            C = 12*slices*66**2
        prefix = (root_up(129**7*C*Q**6, 64**7, 7) if tight
                  else 4*root_up(C*Q**6, 1, 7))
        factors = ((16 if clip else 2)*Q, prefix, root_up(C*R0*Q, 1, 2), endpoint_bound)
    scale = 2**48
    # Each row of the dynamic program is a product of local two-term
    # polynomials. Round each coefficient times scale independently upwards.
    def local(p):
        a,b = ((p+1)//2,(p-3)//2) if compress and extra % p else (p-1,0)
        if primitive:
            # The fixed digits are impossible. Keep the full p-1
            # allowance when either residual coefficient vanishes.
            a = b = (p-1)//2
        weight = 128 if clip and p in primes[-6:] else p+1
        return (
            (scale, up(scale*(a*p+2*b), p*p*p)),
            (root_up(scale**7*weight, 1, 7),
             root_up((scale*a)**7, p**12, 7)+root_up((scale*2*b)**7, p**18, 7)),
            (2*scale, up(scale*a, p)+root_up((scale*2*b)**2, p**3, 2)),
            (2*scale, up(scale*(p*a+(p+1)*b), p*p)),
        )
    weights = {p: local(p) for p in primes}
    cost = [0]*(len(selected)+1)
    for i, factor in enumerate(factors):
        counts = coefficients(primes, set(selected), lambda p: weights[p][i])
        cost = [x+factor*y for x,y in zip(cost, counts)]
    tails = {j: min(phi, up(extra*sum(cost[j:]), scale**len(primes)))
             for j in range(len(selected)+1)}
    if unordered:
        tails = _oriented_tails(primes, selected, weights, factors, cost,
                                scale**len(primes), phi, prefixes)
    return dict(m=m, phi=phi, K=K, H=H, period=prod(selected), selected=selected, tails=tails)



def control():
    """Compare actual lane counts before and after the content-five/eleven merge."""
    from math import gcd
    from experiments.tilted_trace_band import search

    n, m = 1198549307, 385
    factors, _, (_, _, _, lanes) = search(n, m, True)
    assert factors == [30011, 39937]
    full = list(lanes.values())
    distinct = set(full)
    assert (len(full), len(distinct)) == (240, 180)
    for records, expected in ((full, 80), (distinct, 20)):
        assert sum(gcd(a, m) == 55 for a, t, C in records) == expected
        assert all(gcd(a, m) == gcd(t, m) for a, t, C in records)
        assert all(gcd(a, m) in (1, 5, 55) for a, t, C in records)
    print(n, 'rows losing two tests', 80, 'distinct records', 20)


if __name__ == '__main__':
    control()
    from math import log2
    for endpoint, first, extra in ((307, 19, 1), (307, 11, 1), (293, 19, 1705)):
        for merge in (False, True):
            data = forecast(endpoint, first, compress=merge, extra=extra)
            print('endpoint', endpoint, 'first', first, 'extra', extra, 'merge', merge)
            print('log2 H', log2(data['H']), 'log2 phi', log2(data['phi']))
            print('log2 upper bounds by minimum number of degeneracies')
            print({j: round(log2(data['tails'][j]), 5) for j in range(6, 14)})
