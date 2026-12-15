"""Generate positive Jacobi classes using tables indexed only through sqrt(d)."""
from collections import defaultdict
from math import gcd, isqrt

from experiments.divisor_sign_jumps import positive_residues
from experiments.mixed_ratio_heights import jacobi
from experiments.reciprocal_anchor import collect_anchors


def generate(d):
    if d % 4 != 3:
        raise ValueError('reflection requires a modulus congruent to 3 modulo 4')
    bound = isqrt(d)
    denominators = defaultdict(list)
    for b in range(1, bound + 1):
        denominators[gcd(d, b)].append(b)

    # Deduplication is separate from the sign tables and can use linear space.
    output = set()
    calls = lifts = emitted = splits = split_tests = 0
    tables = {}
    for g in sorted(denominators):
        group = denominators[g]
        h, width = d//g, bound//g
        # Every divisor of g occurs earlier, so the first split always suffices.
        for e in tables:
            if e == 1:
                continue
            split_tests += 1
            if g % e == 0:
                f = g//e
                low = [tables[e][x % e] * tables[f][x % f] for x in range(g)]
                splits += 1
                break
        else:
            low = [jacobi(x, g) for x in range(g)]
            calls += g
        tables[g] = low
        high = [0] + [jacobi(a, h) for a in range(1, width+1)]
        calls += width
        for b in group:
            u = b//g
            inv = pow(u, -1, h)
            # Advance inv*a modulo h and its phase modulo g with additions.
            base = phase = 0
            delta, wrap = inv % g, h % g
            for a in range(1, width+1):
                sign = high[u] * high[a]
                base += inv
                phase += delta
                if base >= h:
                    base -= h
                    phase -= wrap
                if phase < 0:
                    phase += g
                if phase >= g:
                    phase -= g
                y = phase
                for x in range(base, d, h):
                    lifts += 1
                    s = sign * low[y]
                    if s:
                        emitted += 1
                        output.add(x if s == 1 else d-x)
                    y += wrap
                    if y >= g:
                        y -= g
    assert lifts <= d
    return sorted(output), dict(gcds=bound, inversions=bound, groups=sorted(denominators),
                                calls=calls, splits=splits, split_tests=split_tests,
                                lifts=lifts, emitted=emitted,
                                unique=len(output), duplicates=emitted-len(output))


def small():
    n = 636_644_293_093
    row, = collect_anchors(n, steps=256, count=1, negative_only=True)
    d, root = row['period'], row['minus_root']
    assert gcd(n*60, d) == 1 and (root*root+d) % n == 0
    residues, stats = generate(d)
    assert residues == sorted(positive_residues(d))
    assert (d, stats['calls'], stats['lifts'], len(residues)) == (5587, 114, 5476, 2700)
    lo, hi = (n-1)//((1 << 20)-1)+1, isqrt(n)
    tested = visited = 0
    for base in range(lo-lo%d, hi+1, d):
        for r in residues:
            x = base + r
            if lo <= x <= hi:
                visited += 1
                if gcd(x, 60) == 1:
                    tested += 1
                    q, remainder = divmod(n, x)
                    if remainder == 0:
                        baseline = sum(gcd(i, 60) == 1 for i in range(lo, x+1))
                        assert (x, q) == (695003, 916031)
                        assert (tested, baseline) == (11337, 23428)
                        print('n', n, 'd', d, 'step', row['step'], 'root', root,
                              'previous direct symbols', d//2, stats, 'visited', visited,
                              'divisions', tested, 'wheel only', baseline, 'pair', x, q)
                        return
    raise AssertionError('no divisor recovered')


if __name__ == '__main__':
    for modulus in range(3, 1024, 4):
        assert generate(modulus)[0] == sorted(positive_residues(modulus))
    shared = generate(675)[1]
    direct = sum(isqrt(675)//g + g for g in shared['groups'])
    assert (shared['splits'], direct, shared['calls']) == (3, 100, 51)
    small()
