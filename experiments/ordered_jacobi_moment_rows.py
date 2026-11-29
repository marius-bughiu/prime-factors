"""Compare ordered half and quarter Jacobi scans with direct rows and exact Bernoulli sums."""

import argparse
import json
from math import isqrt
from pathlib import Path

from experiments.even_moment_pair_bounds import bernoulli_numbers, native_values
from experiments.regulator_trace_controls import jacobi


ORDERS = tuple(range(0, 14, 2))
CASES = ((33, 8), (33, 256), (161, 64), (697, 256), (1769, 512), (153, 64))
RECEIPT = Path(__file__).resolve().parents[1] / "benchmarks" / "ordered-jacobi-moment-rows.json"


def check_parameters(n, u, orders):
    if n <= 1 or n % 8 != 1 or isqrt(n)**2 == n:
        raise ValueError("Expected a positive nonsquare congruent to one modulo eight.")
    if u < 8 or u & (u-1):
        raise ValueError("Expected a power of two at least eight.")
    if any(m < 0 or m % 2 for m in orders):
        raise ValueError("Expected nonnegative even orders.")


def add_row(values, orders, label, base, weight, u):
    sign4 = 1 if label % 4 == 1 else -1
    sign8 = 1 if label % 8 in (1, 3) else -1
    for pair, m in zip(values, orders):
        term = weight * pow(base, m, u)
        pair[0] = (pair[0] + sign4 * term) % u
        pair[1] = (pair[1] + sign8 * term) % u


def direct_rows(n, u, orders):
    """Use J(N-y)=J(y) to cache half a period and evaluate one row from each reflected pair."""
    check_parameters(n, u, orders)
    table = [0]
    calls = 0
    for y in range(1, (n+1)//2):
        table.append(jacobi(y, n))
        calls += 1
    values = [[0, 0] for _ in orders]
    weights = {}
    visits = 0
    scale = -2 * pow(n, -1, u)
    step = u % n
    for j in range(1, u//2, 2):
        y, w = j % n, 0
        for t in range(n):
            w += t * table[min(y, n-y)]
            visits += 1
            y = (y+step) % n
        weights[j] = w
        add_row(values, orders, j, j, scale*w, u)
    return values, weights, {"jacobi_calls": calls, "progression_terms": visits, "rows": len(weights)}


def ordered_rows(n, u, orders, observe=None):
    """Advance the prefix once; the optional observer checks row identities for the benchmark."""
    check_parameters(n, u, orders)
    values = [[0, 0] for _ in orders]
    next_symbol, prefix = 1, 0  # J(0) = 0
    intervals = nonempty_intervals = calls = 0
    for k in range(1, u//2, 2):
        end = (k*n+u-1)//u
        intervals += 1
        nonempty_intervals += next_symbol < end
        while next_symbol < end:
            prefix += jacobi(next_symbol, n)
            calls += 1
            next_symbol += 1
        if observe is not None:
            observe(u*end-k*n, prefix)
        add_row(values, orders, k, n*k, 2*prefix, u)
    return values, {"jacobi_calls": calls, "prefix_terms": next_symbol-1,
                    "intervals": intervals, "nonempty_intervals": nonempty_intervals}



def quarter_rows(n, u, orders, observe=None):
    """Read the first quarter, then reconstruct the higher prefixes in dyadic order."""
    check_parameters(n, u, orders)
    prefixes = [0] * (u//2)
    next_symbol, prefix = 1, 0
    intervals = nonempty_intervals = calls = 0
    for r in range(1, u//4+1):
        end = (r*n+u-1)//u
        intervals += 1
        nonempty_intervals += next_symbol < end
        while next_symbol < end:
            prefix += jacobi(next_symbol, n)
            calls += 1
            next_symbol += 1
        prefixes[r] = prefix

    inferred = 0
    stride = u//8
    while stride:
        for r in range(u//4+stride, u//2, 2*stride):
            # The first index lies in the stored quarter. The second is on a coarser grid.
            prefixes[r] = prefixes[u//2-r] - prefixes[u-2*r]
            inferred += 1
        stride //= 2

    values = [[0, 0] for _ in orders]
    for k in range(1, u//2, 2):
        if observe is not None:
            observe((-k*n) % u, prefixes[k])
        add_row(values, orders, k, n*k, 2*prefixes[k], u)
    return values, {"jacobi_calls": calls, "prefix_terms": next_symbol-1, "intervals": intervals,
                    "nonempty_intervals": nonempty_intervals, "inferred_prefixes": inferred,
                    "stored_prefixes": len(prefixes)}


def odd_source(u, label):
    """Follow a positive coefficient label backwards to its unique original odd row."""
    if not 0 < label < u//2:
        raise ValueError("Expected a strictly positive label below half the modulus.")
    steps = 0
    while label % 2 == 0:
        label = (u-label)//2
        steps += 1
    return label, steps


def streaming_quarter_rows(n, u, orders):
    """Transpose the reconstruction to accumulate each first-quarter prefix immediately."""
    check_parameters(n, u, orders)
    values = [[0, 0] for _ in orders]
    next_symbol, prefix = 1, 0
    calls = intervals = nonempty_intervals = source_terms = parent_steps = 0
    for j in range(1, u//4+1):
        end = (j*n+u-1)//u
        intervals += 1
        nonempty_intervals += next_symbol < end
        while next_symbol < end:
            prefix += jacobi(next_symbol, n)
            calls += 1
            next_symbol += 1
        # A lower index receives a positive contribution from its upper reflection
        # unless it is the midpoint of this reflection. Each reversed negative edge flips sign.
        labels = (j, u//2-j) if j < u//4 else (j,)
        for label in labels:
            source, steps = odd_source(u, label)
            source_terms += 1
            parent_steps += steps
            weight = -2*prefix if steps % 2 else 2*prefix
            add_row(values, orders, source, n*source, weight, u)
    return values, {"jacobi_calls": calls, "prefix_terms": next_symbol-1, "intervals": intervals,
                    "nonempty_intervals": nonempty_intervals, "coefficient_terms": source_terms,
                    "parent_steps": parent_steps, "stored_prefixes": 1}


def check_rounding(n, u, tame):
    """Independently check every tail identity and both possible ceiling corrections."""
    partial = [0]
    for symbol in tame:
        partial.append(partial[-1] + symbol)
    carries = nonzero_carries = 0
    for r in range(u//4+1, u//2):
        x = (r*n+u-1)//u
        y = (n+1)//2-x
        j = ((u//2-r)*n+u-1)//u
        k = ((u-2*r)*n+u-1)//u
        carry = j-y
        if carry not in (0, 1) or k != 2*y+carry or partial[x] != partial[y]-partial[2*y]:
            raise AssertionError("The ceiling endpoints or the reflected tail do not agree.")
        if carry and tame[y] != tame[2*y]:
            raise AssertionError("The two endpoint increments must cancel.")
        carries += carry
        nonzero_carries += bool(carry and tame[y])
    return {"paired_ceiling_carries": carries, "with_nonzero_symbol": nonzero_carries}


def study():
    bernoulli = bernoulli_numbers(max(ORDERS)+1)
    cases = []
    for n, u in CASES:
        direct, weights, direct_work = direct_rows(n, u, ORDERS)

        def check_scan(scan):
            unvisited = weights.copy()

            def compare_weight(j, prefix):
                key = min(j, u-j)
                expected = unvisited.pop(key) * (1 if j == key else -1)
                if n*prefix != expected:
                    raise AssertionError(f"Exact row identity failed at N={n}, U={u}, j={j}.")

            result = scan(n, u, ORDERS, compare_weight)
            if unvisited:
                raise AssertionError("A folded progression row was skipped.")
            return result

        ordered, ordered_work = check_scan(ordered_rows)
        quarter, quarter_work = check_scan(quarter_rows)
        streamed, stream_work = streaming_quarter_rows(n, u, ORDERS)
        tame = [jacobi(y, n) for y in range(n)]
        four, _ = native_values(n, 4, tame, ORDERS, bernoulli)
        eight, _ = native_values(n, 8, tame, ORDERS, bernoulli)
        native = [[four[m] % u, eight[m] % u] for m in ORDERS]
        if any(values != native for values in (direct, ordered, quarter, streamed)):
            raise AssertionError(f"Missing row or mismatched reading at N={n}, U={u}.")
        cases.append({"n": n, "modulus": u, "residues": native,
                      "direct": direct_work, "ordered": ordered_work, "quarter": quarter_work,
                      "streaming_quarter": stream_work, "rounding_control": check_rounding(n, u, tame)})
    return {"orders": list(ORDERS), "cases": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = study()
    if args.check:
        if report != json.loads(RECEIPT.read_text()):
            raise SystemExit("Ordered Jacobi benchmark differs from its receipt.")
        print("Verified exact row weights, reading residues and operation counts for six panels.")
    else:
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
