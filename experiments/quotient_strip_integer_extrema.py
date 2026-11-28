"""Compare integer edge certificates, exact searches and exhaustive trace-box maxima."""

import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from typing import NamedTuple

from experiments.quotient_strip_neighbor_certificate import (
    Direction, FIXTURE as NEIGHBOR_FIXTURE, PRIMES, WHEELS, factor_range, products, schedule,
    shared_extrema, trace_range,
)


FIXTURE = NEIGHBOR_FIXTURE.with_name('quotient-strip-integer-extrema.json')


class Box(NamedTuple):
    zl: int
    zh: int
    wl: int
    wh: int

    def points(self):
        return product(range(self.zl, self.zh+1), range(self.wl, self.wh+1))


class TraceProduct:
    def __init__(self, direction):
        self.a, self.b, self.u, self.v = direction
        self.k = self.a*self.b
        self.t = self.u*self.v
        self.s = self.a*self.v + self.b*self.u
        self.det = self.a*self.v - self.b*self.u
        if abs(self.det) != 1:
            raise ValueError('Expected a unimodular trace pair')

    def coordinates(self, z, w):
        return self.det*(self.v*z-self.b*w), self.det*(self.a*w-self.u*z)

    def value(self, z, w):
        return self.s*z*w-self.t*z*z-self.k*w*w

    def on_z(self, z, low, high):
        # Nearest clamped integer vertex; ties choose the smaller coordinate.
        w = max(low, min(high, (self.s*z+self.k-1)//(2*self.k)))
        return self.value(z, w)

    def on_w(self, w, low, high):
        z = max(low, min(high, (self.s*w+self.t-1)//(2*self.t))) if self.t else high
        return self.value(z, w)

    def strip_maximum(self, box):
        zl, zh, wl, wh = box
        nz, nw = zh-zl+1, wh-wl+1
        # Beyond these strips, incrementing x or y stays in the box and raises x*y.
        strips = ((nz, 0), (0, nw), (self.a, self.u), (self.b, self.v))
        widths = min(strips, key=lambda pair: min(nz, pair[0])+min(nw, pair[1]))
        peaks = [self.on_z(z, wl, wh) for z in range(max(zl, zh-widths[0]+1), zh+1)]
        peaks.extend(self.on_w(w, zl, zh) for w in range(max(wl, wh-widths[1]+1), wh+1))
        return max(peaks), len(peaks)


def peel(direction, trace, box, work):
    zl, zh, wl, wh = box
    layers = 0
    best = 0
    while True:
        layers += 1
        if zh == zl:
            work['peel_integer_lines'] += 1
            return max(best, trace.on_z(zh, wl, wh)), layers
        if wh == wl:
            work['peel_integer_lines'] += 1
            return max(best, trace.on_w(wh, zl, zh)), layers
        best = max(best, trace.on_z(zh, wl, wh), trace.on_w(wh, zl, zh))
        work['peel_integer_lines'] += 2
        zh -= 1
        wh -= 1
        work['peel_residual_bounds'] += 1
        _, upper = shared_extrema(direction, zl, zh, wl, wh, work)
        if upper < best+1:
            return best, layers


def compare(direction, box, target=None):
    trace = TraceProduct(direction)
    setup = Counter()
    minimum, real = shared_extrema(direction, *box, setup)
    zl, zh, wl, wh = box
    edge = max(trace.on_z(zh, wl, wh), trace.on_w(wh, zl, zh))
    boundary = max(edge, trace.on_z(zl, wl, wh), trace.on_w(wl, zl, zh))
    # Independent reference constructs inverse coordinates at every inclusive integer point.
    maximum = 0
    oracle_min = None
    factors = set()
    for z, w in box.points():
        x, y = trace.coordinates(z, w)
        value = x*y
        maximum = max(maximum, value)
        oracle_min = value if oracle_min is None else min(oracle_min, value)
        if value == target:
            factors.add((x, y))
    if oracle_min != minimum or maximum > real:
        raise ArithmeticError('Integer point escaped the continuous extrema')
    strip, lines = trace.strip_maximum(box)
    work = Counter()
    peeled, layers = peel(direction, trace, box, work)
    a, b, u, v = direction
    # At an interior maximizer with greatest z+w, both forward steps strictly decrease.
    cap_x = b*(trace.t-1)+v*(trace.k-1)
    cap_y = a*(trace.t-1)+u*(trace.k-1)
    weight_test = max(0, cap_x)*max(0, cap_y) <= edge
    euler_test = trace.t*zh+trace.k*wh <= 2*edge
    if strip != maximum or peeled != maximum or ((weight_test or euler_test) and edge != maximum):
        raise ArithmeticError('Integer maximum disagrees with a constructive method')
    work.update(boxes=1, brute_cell_products=(zh-zl+1)*(wh-wl+1), strip_integer_lines=lines,
                baseline_real_corner_products=setup['shared_corner_products'],
                baseline_real_edge_maxima=setup['shared_edge_maxima'], outer_integer_edge_lines=2,
                extra_peel_needed=int(layers > 1), outer_edge_misses=int(edge < maximum),
                four_edge_misses=int(boundary < maximum), euler_certifies=int(euler_test),
                weight_cap_certifies=int(weight_test), floored_real_above_maximum=int(real >= maximum+1))
    return work, (minimum, edge, boundary, maximum, real), factors


def product_scan(n, bins, totals, periods, witness):
    factors = set()
    for low, high, direction in bins:
        xlo, xhi = factor_range(n, low, high)
        totals.update(factor_endpoint_square_roots=2, factor_endpoint_divisions=2)
        zl, zh = trace_range(n, *direction[:2], xlo, xhi, totals, 'primary')
        if zl > zh:
            continue
        wl, wh = trace_range(n, *direction[2:], xlo, xhi, totals, 'neighbor')
        box = Box(zl, zh, wl, wh)
        work, (minimum, _, _, maximum, real), matches = compare(direction, box, n)
        totals.update(work)
        inside = {(x, y) for x, y in matches if xlo <= x <= xhi and low <= Fraction(y, x) <= high}
        factors.update(inside)
        for m, row in periods.items():
            old = n-m < minimum and real < n+m
            exact = n-m < minimum and maximum < n+m
            row.update(nonempty_primary_boxes=1, boxes_with_in_range_factor=int(bool(inside)),
                       continuous_certified=int(old), integer_certified=int(exact),
                       continuous_certified_with_factor=int(old and bool(inside)),
                       integer_certified_with_factor=int(exact and bool(inside)))
        if n == 61876949 and box == Box(101958, 101961, 15774, 15790):
            # This auxiliary prime was selected after looking at the two upper bounds.
            m = 4271
            trace = TraceProduct(direction)
            lifts = []
            for z, w in box.points():
                x, y = trace.coordinates(z, w)
                if (x*y-n)%m == 0:
                    lifts.append([z, w, x, y])
            if not (n-m < minimum and maximum < n+m <= real and lifts):
                raise ArithmeticError('Postselected integer-only certificate failed')
            if any(x*y != n for _, _, x, y in lifts):
                raise ArithmeticError('Postselected certificate admitted an incorrect product')
            witness.update(n=str(n), modulus=m, ratio=[str(low), str(high)], direction=list(direction),
                           z=[zl, zh], w=[wl, wh], minimum=minimum, integer_maximum=maximum,
                           real_maximum=str(real), target_plus_modulus=n+m, modular_z_w_x_y=lifts)
    return factors


def independent_grid():
    work = Counter()
    for b in range(2, 8):
        for a in range(b+1, 2*b):
            if gcd(a, b) != 1:
                continue
            v = pow(a, -1, b)
            u = (a*v-1)//b
            for pu, pv in ((u, v), (a-u, b-v)):
                direction = Direction(a, b, pu, pv)
                for x in range(b+pv+1, 41):
                    for y in range(a+pu+1, 41):
                        z, w = a*x+b*y, pu*x+pv*y
                        row, _, _ = compare(direction, Box(z-1, z+1, w-1, w+1))
                        work.update(row)
    return work


def interior_counterexamples():
    examples = []
    for u, v in ((2, 1), (3, 2)):
        d = Direction(5, 3, u, v)
        x, y = 7, 13
        z, w = 5*x+3*y, u*x+v*y
        box = Box(z-1, z+1, w-1, w+1)
        _, (_, _, boundary, maximum, real), hits = compare(d, box, x*y)
        if boundary != 90 or maximum != 91 or hits != {(x, y)}:
            raise ArithmeticError('Three-by-three interior witness failed')
        examples.append(dict(direction=list(d), z=[box.zl, box.zh], w=[box.wl, box.wh],
                             interior=[z, w], expected_factors=[str(x), str(y)],
                             best_integer_boundary=boundary, integer_maximum=maximum, real_maximum=str(real)))
    return examples


def study():
    bins, _ = schedule()
    periods = {p*m: Counter() for p in PRIMES for m in WHEELS}
    totals, expected, witness = Counter(), {}, {}
    for p, q in products():
        n = p*q
        found = product_scan(n, bins, totals, periods, witness)
        if found != {(p, q)}:
            raise ArithmeticError('Input-only scan failed the synthetic factor check')
        expected[str(n)] = [str(p), str(q)]
    if not witness:
        raise ArithmeticError('Missing postselected input')
    return dict(
        cohort='The same 40 seeded synthetic semiprimes and 32 public ratio bins as the neighbor-certificate census. Endpoints are inclusive. Factor labels are checked after scanning each input.',
        grid='All coprime b<a<2b for b=2..7, both Farey parents (u,v), all integer centers b+v<x≤40 and a+u<y≤40. Each box has three by three trace points and positive inverse coordinates.',
        work='A line maximum evaluates a quadratic at its clamped nearest integer vertex, taking the smaller integer at a tie. The peel charges each residual continuous bound including its four corners and one or two edge maxima. The fixed strip chooses the cheapest of increasing x, increasing y, or scanning every line along either axis. Counters for the continuous baseline, integer outer edges, fixed strips, adaptive peeling and brute reference each describe a separate comparison.',
        postselection='The modulus 4271 and its example were selected after inspecting the real and integer maxima. The six prior periods were fixed in the earlier study.',
        fixed_work=totals, fixed_periods={str(m): row for m, row in periods.items()},
        expected_factors=expected, postselected_example=witness, grid_work=independent_grid(),
        interior_counterexamples=interior_counterexamples())


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Integer trace-box extrema differ from the recorded fixture')
    print('Verified integer trace maxima and certificate counts in both bounded cohorts.')
