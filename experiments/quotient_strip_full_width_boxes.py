"""Check the trace widths and count explicit false congruent pairs without scanning the boxes."""

import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from experiments import quotient_strip_neighbor_certificate as trace


BENCHMARKS = Path(__file__).resolve().parents[1] / 'benchmarks'
FIXTURE = BENCHMARKS / 'quotient-strip-full-width-boxes.json'
CASE = 'quartic-first-midpoint-2048'
MODULUS = 64*1021


def endpoints(n, low, high, d):
    xlow, xhigh = trace.factor_range(n, low, high)
    z = trace.trace_range(n, d.a, d.b, xlow, xhigh, Counter(), 'primary')
    w = trace.trace_range(n, d.u, d.v, xlow, xhigh, Counter(), 'neighbor')
    return z, w


def progression(bounds, residue, period):
    lo, hi = bounds
    first = lo+(residue-lo) % period
    return first, max(0, 1+(hi-first)//period)


def witness_families(n, d, z_bounds, w_bounds):
    """One disjoint false product family per unit first-factor residue modulo 64."""
    period = 2*MODULUS
    counts = []
    for x in range(1, 64, 2):
        # Each selected x is coprime to 2*64*1021. Choose the *wrong* lift of N.
        y = (n+MODULUS)*pow(x, -1, period) % period
        z, nz = progression(z_bounds, d.a*x+d.b*y, period)
        w, nw = progression(w_bounds, d.u*x+d.v*y, period)
        zlast, wlast = z+(nz-1)*period, w+(nw-1)*period
        if min(nz, nw) <= 0:
            raise ArithmeticError('A required lifted class is empty')
        # Check both actual extremal trace pairs and the prescribed residue representatives.
        for picked_z, picked_w in ((z, w), (zlast, wlast)):
            if not z_bounds[0] <= picked_z <= z_bounds[1] or not w_bounds[0] <= picked_w <= w_bounds[1]:
                raise ArithmeticError('A residue family escaped its trace box')
            det = d.a*d.v-d.b*d.u
            px = det*(d.v*picked_z-d.b*picked_w)
            py = det*(d.a*picked_w-d.u*picked_z)
            if (px-x) % period or (py-y) % period or (px*py-n) % period != MODULUS:
                raise ArithmeticError('Reconstructed pair lost its incompatible product lift')
        counts.append(nz*nw)
    return counts


def study():
    # The trace ranges and all modular witnesses are computed from the public input alone.
    case = next(c for c in json.loads((BENCHMARKS/'cases.json').read_text()) if c['id'] == CASE)
    n = int(case['n'])
    if n.bit_length() != 2048:
        raise ArithmeticError('Expected a full-width product')
    widths, all_counts, row_totals = [], [], []
    first_patch = None
    for low, high, d in trace.schedule()[0]:
        z_bounds, w_bounds = endpoints(n, low, high, d)
        widths.append([hi-lo for lo, hi in (z_bounds, w_bounds)])
        counts = witness_families(n, d, z_bounds, w_bounds)
        all_counts.extend(counts)
        row_totals.append(sum(counts))
        if low == 1:
            if d != trace.Direction(1, 1, 1, 0):
                raise ArithmeticError('Unexpected first-bin trace basis')
            zl, zh = z_bounds
            wl, wh = w_bounds
            first_patch = dict(ordered=2*wh <= zl, balanced=32*zh <= 65*wl,
                               x_bits=[wl.bit_length(), wh.bit_length()],
                               y_bits=[(zl-wh).bit_length(), (zh-wl).bit_length()])
    if not all(span >= 2**1005 for row in widths for span in row) or min(all_counts) < 2**1976:
        raise ArithmeticError('Explicit widths or modular population fell below the general bound')
    scales = {}
    for e in (499, 503, 504, 508, 511):
        z_bounds, _ = endpoints(n, Fraction(1), Fraction(2**e+1, 2**e),
                                trace.Direction(1, 1, 1, 0))
        scales[str(e)] = dict(first_sum_positions=max(0, z_bounds[1]-z_bounds[0]+1))
    return dict(input_case=CASE, scope='Constructed full-width semiprime. All 32 original bins use the product alone.',
                modulus=MODULUS, false_product_target='N + 65344 modulo 130688',
                residues_per_bin=32, minimum_trace_span_floor_log2=(min(map(min, widths)).bit_length()-1),
                minimum_false_pairs_per_residue_floor_log2=min(all_counts).bit_length()-1,
                minimum_false_pairs_per_bin_floor_log2=min(row_totals).bit_length()-1,
                first_bin_coordinate_checks=first_patch, first_bin_dyadic_widths=scales)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Full-width trace-box evidence differs from the stored values')
    print('Verified the full-width trace intervals and explicit families of false modular products.')
