"""Verify the cyclic complement search on every eligible prime pair at widths 8–12.

Run with python3 -m experiments.cyclic_complement_census. All output goes to stdout.
"""

from itertools import combinations
from statistics import median
from typing import NamedTuple

from experiments.cyclic_complement_positions import measure
from scripts.factor import primes_through


class Observation(NamedTuple):
    p: int
    q: int
    slack: int
    candidates: int
    ranks: tuple


def bits(value):
    return [i for i in range(value.bit_length()) if value & (1 << i)]


def direct_candidates(n, width):
    """Enumerate whole supports from the residue inequalities, without prefix pruning."""
    radix = 1 << width
    low, cyclic = bits(n % radix), bits(n % (radix-1))
    for weight in range(1, 5):
        survivors = set()
        for partner in range(1, 5):
            low_slack = weight*partner - len(low)
            if low_slack < 0:
                continue
            prior = [i for i in range(1, width-1)
                     if width-i < low_slack or any(i <= s <= i+low_slack for s in low)]
            if len(prior) < max(weight, partner)-1:
                continue
            terms = (weight-1)*(partner-1)
            if terms == 0 and cyclic:
                continue
            allowed = set(range(width))
            if 0 < terms < width:
                slack = terms-len(cyclic)
                if not cyclic or slack < 0:
                    continue
                allowed = {i for i in range(width) if any((s-i) % width <= slack for s in cyclic)}
            for support in combinations(prior, weight-1):
                room = sum(all((i+j) % width in allowed for i in support) for j in prior)
                if room >= partner-1:
                    survivors.add(support)
        for support in sorted(survivors):
            yield radix-1-sum(1 << i for i in support)


def census(primes, width):
    radix = 1 << width
    admitted = [p for p in primes if p.bit_length() == width and len(bits(radix-p)) <= 4]
    for p, q in combinations(admitted, 2):
        n = p*q
        if n.bit_length() != 2*width:
            continue
        candidates = list(direct_candidates(n, width))
        hits = [(i, f) for i, f in enumerate(candidates, 1) if n % f == 0]
        if sorted(f for _, f in hits) != [p, q]:
            raise ValueError(f"{n} lost a divisor in the independent census")
        observed = measure(n)
        if (observed["divisions"], observed["factor"]) != hits[0]:
            raise ValueError(f"{n} has inconsistent first hit, expected {hits[0]}")
        terms = (len(bits(radix-p))-1)*(len(bits(radix-q))-1)
        yield Observation(p, q, terms-len(bits(n % (radix-1))), len(candidates),
                          tuple(index for index, _ in hits))


def summarize(rows):
    first = [row.ranks[0] for row in rows]
    return len(first), first.count(1), median(first), max(first)


# Within each width, groups are all pairs, zero actual cyclic slack, and positive slack.
# Entries give pairs, hits on division one, median divisions, and maximum divisions.
EXPECTED = {
    8: ((99, 16, 4, 32), (51, 16, 2, 4), (48, 0, 19, 32)),
    9: ((188, 30, 8, 38), (121, 30, 4, 17), (67, 0, 14, 38)),
    10: ((466, 55, 17, 79), (161, 55, 2, 22), (305, 0, 30, 79)),
    11: ((558, 17, 15, 115), (230, 17, 8, 54), (328, 0, 29.5, 115)),
    12: ((908, 100, 26, 157), (298, 100, 2, 17), (610, 0, 47, 157)),
    "all": ((2219, 218, 16, 157), (861, 218, 3, 54), (1358, 0, 33, 157)),
}


def report(width, rows):
    groups = (rows, [r for r in rows if r.slack == 0], [r for r in rows if r.slack > 0])
    results = tuple(summarize(group) for group in groups)
    if results != EXPECTED[width]:
        raise ValueError(f"Width {width} yielded {results}, expected {EXPECTED[width]}")
    for label, (pairs, on_first, middle, worst) in zip(("all", "zero", "positive"), results):
        print(f"{str(width):>5}  {label:>8}  {pairs:>5}  {on_first:>10}  {middle:>6g}  {worst:>7}")


def main():
    primes = primes_through(4095)
    total = []
    print("Width     Slack  Pairs  First hits  Median  Maximum")
    for width in range(8, 13):
        rows = list(census(primes, width))
        report(width, rows)
        total.extend(rows)
    report("all", total)
    for group, expected in ((total, Observation(2879, 3391, 5, 165, (157, 158))),
                            ([r for r in total if r.slack == 0], Observation(1511, 1879, 0, 84, (54, 56)))):
        worst = max(group, key=lambda row: row.ranks[0])
        if worst != expected:
            raise ValueError(f"Unexpected worst-case witness {worst}")
        print(f"{worst.p * worst.q} = {worst.p} × {worst.q}, slack {worst.slack}, "
              f"divisors at {worst.ranks[0]} and {worst.ranks[1]} of {worst.candidates}")


if __name__ == "__main__":
    main()
