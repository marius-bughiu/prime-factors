"""Small cold reconstruction control for positive odd factors of NAF weights 3 and 4.

Run python3 -m experiments.signed_sparse_exponent_system. The leading exponents
are enumerated from the product size. Each pair leaves three unknown interior
exponents. References to the example's factors occur only in post-run checks.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, isqrt, prod

from experiments.gap_coverage import primes_through
from experiments.signed_trinomial_factors import signed_digits


ZERO = (0, 0, 0)
X = (1, 0, 0)
Y = (0, 1, 0)
Z = (0, 0, 1)


def top_pairs(n):
    """For NAF top u, 2^(u-1) < value < 3*2^(u-1)."""
    bits = n.bit_length()
    # The magnitude inequality leaves at most four possible sums of top indices.
    pairs = [(u, total-u) for total in range(max(10, bits-2), bits+2)
             if (1 << (total-2)) < n < 9*(1 << (total-2)) for u in range(4, total-5)]
    return sorted(pairs, key=lambda pair: (abs(sum(pair)-(bits-1)), abs(pair[0]-pair[1]), pair))


def atoms(tops, target):
    u, v = tops
    left = [(ZERO, 0), (X, 0), (ZERO, u)]
    right = [(ZERO, 0), (Y, 0), (Z, 0), (ZERO, v)]
    pairs = [(tuple(a+b for a, b in zip(row, col)), c+d)
             for row, c in left for col, d in right]
    return pairs + [(ZERO, position) for position, _ in target]


def equations(forms, gap, limits, counts):
    """All possible neighboring-height equations. Strip scalar rows and duplicates."""
    by_normal = defaultdict(set)
    for (a, c), (b, d) in combinations(forms, 2):
        counts["atom_pairs"] += 1
        normal = tuple(x-y for x, y in zip(a, b))
        if normal == ZERO:
            continue
        sign = next(x for x in normal if x)
        normal = tuple(sign*x for x in normal)
        center = sign*(d-c)
        low = sum(min(a*lo, a*hi) for a, (lo, hi) in zip(normal, limits))
        high = sum(max(a*lo, a*hi) for a, (lo, hi) in zip(normal, limits))
        for rhs in range(max(low, center-gap), min(high, center+gap)+1):
            counts["equation_insertions"] += 1
            by_normal[normal].add(rhs)
    return {normal: sorted(rhs) for normal, rhs in sorted(by_normal.items())}


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def bases(menu, counts):
    for a, b, c in combinations(menu, 3):
        counts["normal_triples"] += 1
        bc = cross(b, c)
        det = dot(a, bc)
        if det:
            yield (a, b, c), det, tuple(zip(bc, cross(c, a), cross(a, b)))


def values(positions):
    """The leading sign is positive; all other NAF signs are still unknown."""
    return [sum(sign*(1 << pos) for sign, pos in zip(signs, positions[:-1]))+(1 << positions[-1])
            for signs in product((-1, 1), repeat=len(positions)-1)]


def positions_ok(tops, xyz):
    u, v = tops
    x, y, z = xyz
    return 2 <= x <= u-2 and 2 <= y <= z-2 and z <= v-2


def check_signs(n, tops, xyz, counts):
    u, v = tops
    x, y, z = xyz
    left = values((0, x, u))
    right = values((0, y, z, v))
    for p, q in product(left, right):
        counts["signed_products"] += 1
        if p*q == n:
            counts["divisions"] += 1
            quotient, remainder = divmod(n, p)
            if remainder or quotient != q:
                raise ArithmeticError("Inconsistent product and division")
            return p, q
    return None


def solve_top(n, tops, target, gap, counts):
    u, v = tops
    limits = ((2, u-2), (2, v-4), (4, v-2))
    menu = equations(atoms(tops, target), gap, limits, counts)
    counts["equations"] += sum(map(len, menu.values()))
    counts["normal_classes"] += len(menu)
    # There are (u-3) first interiors and C(v-4,2) separated interior pairs.
    capacity = (u-3)*comb(v-4, 2)
    seen = set()
    for normals, det, adjugate in bases(menu, counts):
        counts["independent_normals"] += 1
        for rhs in product(*(menu[row] for row in normals)):
            counts["systems"] += 1
            numerators = tuple(dot(row, rhs) for row in adjugate)
            if any(num % det for num in numerators):
                continue
            counts["integral_systems"] += 1
            xyz = tuple(num//det for num in numerators)
            if xyz in seen or not positions_ok(tops, xyz):
                continue
            seen.add(xyz)
            counts["position_tuples"] += 1
            pair = check_signs(n, tops, xyz, counts)
            if pair:
                return pair, (normals, rhs, xyz)
            if len(seen) == capacity:
                counts["exhausted_top_domains"] += 1
                return None
    return None


def cold(n):
    """Finite control with the fixed weight promise (3,4); unequal widths are included."""
    if n < 3 or n % 2 == 0:
        raise ValueError("Expected an odd positive product")
    target = signed_digits(n)
    length = 12+len(target)
    gap = (length-1).bit_length()-1
    pairs = top_pairs(n)
    counts = Counter(top_pairs=len(pairs), raw_equation_cap=(2*gap+1)*comb(length, 2))
    for tops in pairs:
        counts["top_pairs_visited"] += 1
        hit = solve_top(n, tops, target, gap, counts)
        if hit:
            factors, witness = hit
            return factors, tops, witness, counts
    return None, None, None, counts


def direct_trial(n):
    """Small-input reference: a candidate three-digit factor alone can be divided out."""
    roots = set()
    for u, _ in top_pairs(n):
        for x in range(2, u-1):
            roots.update(values((0, x, u)))
    for trial, p in enumerate(sorted(roots), 1):
        q, rem = divmod(n, p)
        if not rem and q > 1 and len(signed_digits(q)) == 4:
            return (p, q), trial
    return None, len(roots)


def rank_three(normals):
    return any(dot(a, cross(b, c)) != 0 for a, b, c in combinations(normals, 3))


def position_census(n, tops):
    """Count which triples have any guessed independent system, apart from signs."""
    target = signed_digits(n)
    gap = (12+len(target)-1).bit_length()-1
    u, v = tops
    limits = ((2, u-2), (2, v-4), (4, v-2))
    menu = equations(atoms(tops, target), gap, limits, Counter())
    total = retained = 0
    for xyz in product(*(range(low, high+1) for low, high in limits)):
        if not positions_ok(tops, xyz):
            continue
        total += 1
        retained += rank_three([row for row, rhs in menu.items() if dot(row, xyz) in rhs])
    return retained, total


def system_census(n, correct_tops):
    """Count every independent triple at every public leading-position guess."""
    target = signed_digits(n)
    gap = (12 + len(target) - 1).bit_length() - 1
    total = at_correct_tops = 0
    for u, v in top_pairs(n):
        bounds = ((2, u - 2), (2, v - 4), (4, v - 2))
        menu = equations(atoms((u, v), target), gap, bounds, Counter())
        count = sum(prod(len(menu[row]) for row in normals)
                    for normals, _, _ in bases(menu, Counter()))
        if (u, v) == correct_tops:
            at_correct_tops = count
        total += count
    return at_correct_tops, total


def true_block_rank(n, p, q):
    """Post-run check using genuine balanced blocks, independent of the guessed basis."""
    lp, rq, target = map(signed_digits, (p, q, n))
    filled = (lp[1][0], rq[1][0], rq[2][0])
    forms = atoms((lp[-1][0], rq[-1][0]), target)
    signs = [left[1]*right[1] for left in lp for right in rq]+[-s for _, s in target]
    terms = sorted((dot(row, filled)+offset, i, row, sign)
                   for i, ((row, offset), sign) in enumerate(zip(forms, signs)))
    gap = (len(terms)-1).bit_length()-1
    blocks, edges = [], []
    last_height, last_row = 0, ZERO
    subtotal = size = 0
    for height, _, row, sign in terms:
        if size:
            assert 0 <= height-last_height <= gap
            edges.append(tuple(current-previous for current, previous in zip(row, last_row)))
        subtotal += sign*(1 << height)
        size += 1
        last_height, last_row = height, row
        if subtotal == 0:
            blocks.append(size)
            size = 0
    assert subtotal == 0 and sum(blocks) == len(forms)
    return blocks, rank_three(edges)


def main():
    n = 8_475_913
    factors, tops, witness, counts = cold(n)
    assert factors == (2081, 4073)
    lhs, rhs = map(signed_digits, factors)
    assert (len(lhs), len(rhs)) == (3, 4)
    assert set(lhs) & {(i, -s) for i, s in rhs} == {(5, 1)}
    assert 5 not in {i for i, _ in signed_digits(n)}
    normals, targets, xyz = witness
    assert all(dot(row, xyz) == rhs for row, rhs in zip(normals, targets))
    assert xyz == (lhs[1][0], rhs[1][0], rhs[2][0])
    assert tops == (lhs[-1][0], rhs[-1][0])
    assert (counts["systems"], counts["position_tuples"], counts["signed_products"]) == (173, 16, 511)
    other, trials = direct_trial(n)
    assert other == factors
    fermat = sum(factors)//2-isqrt(n-1)
    blocks, full_rank = true_block_rank(n, *factors)
    assert full_rank
    retained, all_positions = position_census(n, tops)
    assert (retained, all_positions) == (224, 224)
    cap = counts["raw_equation_cap"]
    print(f"{n} = {factors[0]} × {factors[1]}. NAF counts (3,4), leading exponents {tops}, interiors {xyz}.")
    print(f"Equations {list(zip(normals, targets))}. First-hit work {dict(counts)}.")
    print(f"At the winning tops the rank test retains {retained}/{all_positions} position tuples. "
          f"Genuine zero blocks have sizes {blocks} and rank 3.")
    print(f"At most {counts['top_pairs']} × C({cap},3) independent systems before ordering and pruning.")
    at_tops, all_tops = system_census(n, tops)
    assert (at_tops, all_tops) == (152876, 9980483)
    print(f"The bounded public menu has {at_tops} independent systems at the correct tops, "
          f"and {all_tops} across all top guesses. Each position tuple has 32 sign choices.")
    print(f"Direct weight-three trial {trials} divisions. Ordinary Fermat {fermat} midpoints.")



def controls():
    # The unequal-width fixture needs eight public top cases in the same fixed order.
    pair, tops, _, work = cold(14023)
    assert pair == (37, 379) and tops == (5, 9)
    assert (work["top_pairs_visited"], work["systems"], work["signed_products"]) == (8, 371, 2649)
    assert system_census(14023, tops) == (14824, 199959)
    print("Unequal-width check: 14023 = 37 × 379 after 8 top pairs, 371 systems and 2649 signed products.")

    primes = primes_through(127)
    left = [p for p in primes if len(signed_digits(p)) == 3]
    right = [q for q in primes if len(signed_digits(q)) == 4]
    highest = 0
    for p, q in product(left, right):
        recovered, _, _, work = cold(p*q)
        assert recovered == (p, q)
        assert true_block_rank(p*q, p, q)[1]
        highest = max(highest, work["systems"])
    assert (len(left)*len(right), highest) == (128, 197)
    absent, _, _, work = cold(509)
    assert absent is None and work["exhausted_top_domains"] == work["top_pairs"]
    print("All 128 weight-(3,4) prime pairs through 127 recovered, at most 197 systems. "
          "The prime control 509 exhausted its only top pair.")


if __name__ == "__main__":
    main()
    controls()
