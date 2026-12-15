"""Price a split of a Fermat test budget between the ends of a periodic wheel."""
from math import isqrt
import json
from pathlib import Path

from experiments.fermat_geometry import seeds
from experiments.pascal_reading_curve import primes_through


# One product-independent 256-entry table. Each entry is between 0 and 15.
ROOTS = bytes(isqrt(i) for i in range(256))


def wheel(n, bits):
    """One product root and width-cap division. Never enumerate the full interval."""
    s = isqrt(n)
    assert s*s < n
    cap = 2**bits-1
    end = (cap+n//cap)//2
    starts = seeds(n, s)
    d = len(starts)
    full, tail = divmod(end-s, 72)
    count = full*d + sum(x <= tail for x in starts)

    def at(i):
        assert 0 <= i < count
        block, lane = divmod(i, d)
        return s+72*block+starts[lane]

    return starts, count, at


def bracket(delta):
    """Use at most eight leading bits to enclose a root, rounding outwards."""
    shift = max(0, (delta.bit_length()+1)//2-4)
    digit = ROOTS[delta >> (2*shift)]
    return digit << shift, (digit+1) << shift


def endpoint(n, h):
    delta = h*h-n
    lo, hi = bracket(delta)
    return h, delta, lo, hi


def increment(x, y, lower):
    """Bound Q(y)-Q(x) by a rational pair. Inputs store h, D, low, high."""
    index = 3 if lower else 2
    den = x[index]+y[index]
    assert den > 0
    return (y[0]-x[0])*den+y[1]-x[1], den


def narrower(left, right, i, j):
    """Prove width i <= width j by comparing movement at the two ends."""
    # When i<j, both endpoints shift right going from j to i.
    # Width falls if the lower endpoint moves at least as far.
    u, v = sorted((i, j))
    x, y = (left, right) if i < j else (right, left)
    a, b = increment(x[v], x[u], True)
    c, e = increment(y[v], y[u], False)
    return a*e >= c*b


def plan(n, count, at, d, k):
    """Two discriminants and two byte lookups per choice. No full roots."""
    assert 0 <= k < count
    if count == k+1:
        # Exactly one midpoint remains. Its two endpoints coincide for every split.
        return 0, [], 0
    choices = range(min(k+1, d))
    left = [endpoint(n, at(k-t)) for t in choices]
    right = [endpoint(n, at(count-1-t)) for t in choices]
    bounds = [(b-a+lb-ua, b-a+ub-la)
              for (a, _, la, ua), (b, _, lb, ub) in zip(left, right)]
    for t, (_, ceiling) in enumerate(bounds):
        if all(ceiling <= floor for j, (floor, _) in enumerate(bounds) if j != t):
            return t, bounds, 0
    # When absolute brackets overlap, compare the changes instead.
    # Each comparison uses two small-gap products and two cross products.
    comparisons = 0
    for i in choices:
        for j in choices:
            if i == j:
                continue
            comparisons += 1
            if not narrower(left, right, i, j):
                break
        else:
            return i, bounds, comparisons
    return None, bounds, comparisons


def search(n, count, at, k, t):
    """Try k candidates, then bound the remaining interval with up to two more roots.

    An exact square at either boundary can itself reveal a factor. We return a
    hit immediately, including when a boundary test rather than a budgeted test
    found it. The example uses separate endpoints and all probes miss.
    """
    assert 0 <= t <= k < count
    indices = [*range(k-t), *range(count-t, count), k-t]
    if count > k+1:
        indices.append(count-1-t)
    bounds = []
    for cost, i in enumerate(indices, start=1):
        h = at(i)
        delta = h*h-n
        root = isqrt(delta)
        if root*root == delta:
            return (h-root, h+root), cost, None
        if cost > k:
            bounds.append(h+root)
    return None, cost, (bounds[0]+1, bounds[-1])


def grid(lo, hi, r, m):
    return (hi-r)//m - (lo-1-r)//m


def prices(n, count, at, k, r, m):
    """Diagnostic full comparison, separate from the proposed search.

    Price hypothetical intervals even if one of the proposed searches could
    have split the input earlier. Include squares at either endpoint exactly.
    """
    out = []
    for t in range(k+1):
        a, b = at(k-t), at(count-1-t)
        lo, hi = a+1+isqrt(a*a-n-1), b+isqrt(b*b-n)
        out.append(grid(lo, hi, r, m))
    return out


def example():
    n, k = 39_512_653, 5
    starts, count, at = wheel(n, 13)
    d = len(starts)
    assert (starts, count) == ([2, 10, 20, 28], 13)
    t, bounds, comparisons = plan(n, count, at, d, k)
    assert t == 1 and comparisons == 0
    assert bounds == [(776, 968), (482, 674), (904, 1096), (902, 1062)]
    ordinary = search(n, count, at, k, 0)
    split = search(n, count, at, k, t)
    for result in (ordinary, split):
        pair, roots, interval = result
        assert pair is None and roots == k+2 and interval[0] <= 7451 <= interval[1]
    raw = prices(n, count, at, k, 0, 1)
    odd = prices(n, count, at, k, 1, 2)
    assert raw == [790, 613, 993, 1039, 1156, 1101]
    assert odd == [395, 307, 496, 519, 578, 551]
    assert all(search(n, count, at, k, j)[0] is None for j in range(k+1))
    assert n == 5303*7451 and at(6) == (5303+7451)//2
    # Seven ascending tests would hit the true midpoint in this example.
    assert search(n, count, at, 7, 0)[:2] == ((5303, 7451), 7)
    print(n, "seeds", starts, "width bounds", bounds, "top allocation", t)
    print("All integers", raw, "odd integers", odd, "intervals", ordinary[2], split[2])
    print("Each search: 1 seed root, 5 trials, 2 boundary roots. Split planner:",
          2*len(bounds), "extra discriminant evaluations and byte lookups.")


def census():
    """All full 24-bit products of distinct 12-bit primes, when k=5 leaves a row."""
    primes = [p for p in primes_through(4095) if p.bit_length() == 12]
    eligible = certified = saved = first_pass = work = singleton = 0
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            n = p*q
            if n.bit_length() != 24:
                continue
            starts, count, at = wheel(n, 12)
            k, d = 5, len(starts)
            if k >= count:
                continue
            assert all(at(j+d) == at(j)+72 for j in range(count-d))
            t, bounds, comparisons = plan(n, count, at, d, k)
            if count == k+1:
                singleton += 1
                assert (t, bounds, comparisons) == (0, [], 0)
                pair, cost, _ = search(n, count, at, k, t)
                assert pair == (p, q) and cost <= k+1
            eligible += 1
            first_pass += comparisons == 0 and count > k+1
            work += comparisons
            certified += t is not None
            saved += k+1-len(bounds)
            for r, m in [(0, 1), (1, 2), (3, 7)]:
                raw = prices(n, count, at, k, r, m)
                assert all(raw[j % d] <= raw[j]+1 for j in range(k+1))
                if t is not None:
                    assert raw[t] <= min(raw)+1
    assert (eligible, first_pass, certified, work, saved, singleton) == (
        10385, 86, 8792, 40464, 17008, 1747)
    print(f"{eligible} eligible products, {singleton} singletons, {first_pass} certified on first pass, "
          f"{certified} total certified, {work} rational comparisons, "
          f"{saved} of {eligible*6} hypothetical allocations omitted")


def full_width():
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    n = int(next(case["n"] for case in json.loads(path.read_text())
                 if case["id"] == "sparse-product-positions-2048"))
    starts, count, at = wheel(n, 1024)
    k, d = 252, len(starts)
    t, bounds, comparisons = plan(n, count, at, d, k)
    raw = prices(n, count, at, k, 0, 1)
    assert d == 4 and len(bounds) == 4
    assert all(raw[j % d] <= raw[j]+1 for j in range(k+1))
    assert t == 0 and comparisons == 3 and raw.index(min(raw)) == 0
    assert min(raw).bit_length() == 1022
    assert raw[t] <= min(raw)+1
    assert search(n, count, at, k, t)[:2] == (None, k+2)
    print("2,048-bit control:", len(bounds), "instead of", k+1, "allocations,",
          "byte planner", t, "comparisons", comparisons, "minimum at", raw.index(min(raw)),
          "smallest count bits", min(raw).bit_length())


if __name__ == "__main__":
    example()
    census()
    full_width()
