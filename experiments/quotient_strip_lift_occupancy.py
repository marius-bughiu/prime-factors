"""Count low-word classes in thin rectangles on the modular hyperbola xy = n modulo h²."""

import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random


FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/quotient-strip-lift-occupancy.json'


@lru_cache(maxsize=None)
def inverses(h):
    return {x: pow(x, -1, h*h) for x in range(1, h*h, 2)}


def lifts(n, h, x0, y0, a, b):
    """Return actual integer points, including when an interval wraps modulo h²."""
    modulus = h*h
    inverse = inverses(h)
    groups = defaultdict(list)
    for x in range(x0 | 1, x0+h*a+1, 2):
        y = y0+(n*inverse[x%modulus]-y0)%modulus
        if y <= y0+h*b:
            groups[x%h].append((x, y))
    return groups


def determinant(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def finite_bound(h, dx, dy):
    """For modulus ≥4 only one sign yields an odd square; modulus 2 has just one odd class."""
    def valuations(t):
        return Counter((j & -j).bit_length()-1 for j in range(1, t+1))
    xs, ys = valuations(dx), valuations(dy)
    total = 0
    for v in xs.keys() & ys.keys():
        if h//(1<<v) < 2:
            raise ArithmeticError('Reduced modulus must retain a factor of two')
        total += 4*(1<<v)*xs[v]*ys[v]
    return min(h//2, total)


def make_row(h, a, b):
    bounds = [finite_bound(h, a//s, b//s) for s in range(1, min(a, b)+2)]
    return dict(boxes=0, maximal_occupancy=0, boxes_with_heavy_class=[0]*len(bounds),
                maximum_heavy_classes=[0]*len(bounds), class_bounds=bounds)


def check_box(n, h, x0, y0, a, b, row, work, *, brute=False):
    if max(a, b) >= h or a*b > h:
        raise ValueError('Rectangle exceeds the thin range')
    groups = lifts(n, h, x0, y0, a, b)
    if brute:
        oracle = {(x, y) for x in range(x0, x0+h*a+1) for y in range(y0, y0+h*b+1)
                  if (x*y-n)%(h*h) == 0}
        if oracle != {p for group in groups.values() for p in group}:
            raise ArithmeticError('Inverse scan missed or added a congruence solution')
        work['directly_enumerated_boxes'] += 1
    row['boxes'] += 1
    max_size = max(map(len, groups.values()), default=0)
    row['maximal_occupancy'] = max(row['maximal_occupancy'], max_size)
    if max_size > min(a, b)+1:
        raise ArithmeticError('A coordinate has too many distinct lifts')
    heavy = [0]*len(row['class_bounds'])
    for points in groups.values():
        work['occupied_classes'] += 1
        work['modular_points'] += len(points)
        if len(points) < 2:
            continue
        work['collinearity_determinants'] += len(points)-2
        if any(determinant(points[0], points[1], p) for p in points[2:]):
            raise ArithmeticError('Noncollinear points in a thin class')
        differences = []
        for (x, y), (xx, yy) in zip(points, points[1:]):
            if (xx-x)%h or (yy-y)%h or not xx > x or y == yy:
                raise ArithmeticError('Bad unwrapped low-class displacement')
            differences.append(((xx-x)//h, abs(yy-y)//h))
        for s in range(1, len(points)):
            heavy[s-1] += 1
            if not any(dx <= a//s and dy <= b//s for dx, dy in differences):
                raise ArithmeticError('Heavy collinear class has no short simultaneous displacement')
    for j, count in enumerate(heavy):
        s = j+1
        bound = row['class_bounds'][j]
        if count > bound or bound > 4*(a//s)*(b//s):
            raise ArithmeticError('Heavy-class count exceeded its valuation bound')
        row['boxes_with_heavy_class'][j] += int(count > 0)
        row['maximum_heavy_classes'][j] = max(row['maximum_heavy_classes'][j], count)


def selected_offsets(h, rng):
    m = h*h
    if h <= 8:
        return list(product(range(m), repeat=2))
    return [(0, 0), (m-1, m-1), (-1, m-1), (m-h//2, 2*m-h-1), (m//2+1, m-h//2)] + [
        (rng.randrange(-m, 2*m), rng.randrange(-m, 2*m)) for _ in range(5)]


def square_census():
    rng = Random(7783217)
    rows, work = {}, Counter()
    for e in range(2, 8):
        h = 1<<e
        m = h*h
        odds = range(1, m, 2)
        ns = odds if h <= 32 else rng.sample(odds, 150)
        widths = range(1, isqrt((h-1)//2)+1)
        for size in widths:
            rows[f'{h}/{size}'] = make_row(h, size, size)
        for n in ns:
            offsets = selected_offsets(h, rng)
            for size in widths:
                for x0, y0 in offsets:
                    direct = h <= 8 and x0 in (0, m-1) and y0 in (0, m-1)
                    check_box(n, h, x0, y0, size, size, rows[f'{h}/{size}'], work, brute=direct)
    return rows, work


def rectangular_controls():
    # Include the sharp sufficient condition a*b=h and both orientations.
    rows, work = {}, Counter()
    for h, a, b in ((4, 2, 2), (8, 2, 4), (8, 4, 2), (16, 4, 4), (16, 2, 8), (16, 8, 2)):
        row = make_row(h, a, b)
        for n in range(1, h*h, 2):
            for x0, y0 in ((0, 0), (h*h-h+1, -h-1), (-1, h*h-1)):
                check_box(n, h, x0, y0, a, b, row, work, brute=True)
        rows[f'{h}/{a}/{b}'] = row
    return rows, work


def half_open_low_byte():
    """A public residue and coordinate range can be shared by different exact products."""
    pairs = [(x, y) for x, y in product(range(48), repeat=2) if x*y%256 == 135]
    via_inverse = [(x, 135*pow(x, -1, 256)%256) for x in range(1, 48, 2)]
    if pairs != [(x, y) for x, y in via_inverse if y < 48]:
        raise ArithmeticError('Low-byte inversion disagrees with complete ordered-pair enumeration')
    counts = Counter(x*y for x, y in pairs)
    if len(pairs) != 12 or (17, 23) not in pairs or (41, 47) not in pairs:
        raise ArithmeticError('Expected distinct factor pairs sharing the low byte')
    return dict(square='[0,48) × [0,48)', modulus=256, residue=135,
                ordered_pairs=[list(pair) for pair in pairs],
                ordered_pair_counts_by_product={str(n): counts[n] for n in sorted(counts)})


def examples():
    h, n = 8, 11
    pts = lifts(n, h, 1, 3, 3, 3)[1]
    area = determinant(*pts)
    if area != -512:
        raise ArithmeticError('Expected noncollinear counterexample just above h')
    saturated = []
    for h in (4, 8, 16, 32, 64, 128):
        size = isqrt(h)
        actual = lifts(h*h-1, h, 1, -1, size, size)[1]
        if actual != [(1+h*i, -1+h*i) for i in range(size+1)]:
            raise ArithmeticError('Saturated collinear class changed')
        saturated.append(dict(h=h, span=size, points=len(actual)))
    return dict(noncollinear=dict(h=8, n=11, x=[1, 25], y=[3, 27], low_x=1,
                                  points=[list(p) for p in pts], determinant=area),
                saturation=saturated, half_open_low_byte=half_open_low_byte())


def study():
    squares, census = square_census()
    rectangles, edge = rectangular_controls()
    return dict(
        convention='The square census and boundary controls use inclusive coordinate spans h*a and h*b; all coordinates are unwrapped integer representatives. Heavy means at least s+1 points sharing x mod h. Arrays are indexed by s=1,2,... .',
        sample='Square census uses 2*L²<h. For h=4,8 it covers all odd n mod h² and all origin residues in both axes. For h=16,32 it covers every odd n at ten selected origins. For h=64,128 it uses 150 distinct odd n and ten selected origins per input with Random(7783217). Rectangle controls have a*b=h, all odd n and three prespecified origins.',
        bound='For T=floor(a/s), U=floor(b/s), A_v and B_v count the positive integers up to T and U with 2-adic valuation v. The tested bound is min(h/2,4*sum(2^v*A_v*B_v)). Modular pairs can include false integer products.',
        square_work=census, square_rows=squares, boundary_work=edge, boundary_rows=rectangles,
        examples=examples())


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Low-word occupancy census differs from the recorded fixture')
    print('Verified modular rectangle occupancies, short displacements and the boundary counterexample.')
