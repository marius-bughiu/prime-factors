"""Bounded search after removing the partial products of known binary digits."""

def occupied(n):
    while n:
        bit = n & -n
        yield bit.bit_length() - 1
        n -= bit


def possible_positions(residual, remaining_terms):
    if residual < 0:
        return None
    bits = tuple(occupied(residual))
    loss = remaining_terms - len(bits)
    if loss < 0:
        return None
    positions = {j for b in bits for j in range(max(0, b - loss), b + 1)}
    return positions, len(bits)


def search_product(n):
    """Try weights 2, 3 and 4 and at most eight carries, using only the product."""
    if n <= 1 or n % 2 == 0:
        raise ValueError("Expected an odd product greater than one")
    h = (n.bit_length() - 1) // 2
    ends = 1 + (1 << h)
    partial_budget = bin(n).count("1") + 8
    work = dict(trials_by_weight=[], prefix_checks=0, partner_checks=0, factor=None, cofactor=None)

    def test(candidate, partner_weight):
        work["trials_by_weight"][-1] += 1
        cofactor, rem = divmod(n, candidate)
        if rem or cofactor <= 1 or cofactor.bit_length() != h + 1 or bin(cofactor).count("1") > partner_weight:
            return False
        work.update(factor=candidate, cofactor=cofactor)
        return True

    for weight in range(2, min(4, h + 1) + 1):
        work["trials_by_weight"].append(0)
        partner_weight = partial_budget // weight
        terms = weight * partner_weight
        endpoint = possible_positions(n - ends * ends, terms - 4)
        if endpoint is None:
            continue
        positions, residual_weight = endpoint
        interior = sorted(i for i in positions if 0 < i < h and i + h in positions)
        if weight == 2:
            work["partner_checks"] += 1
            if residual_weight + 4 <= weight * (2 + len(interior)) and test(ends, partner_weight):
                break
            continue

        for index, first in enumerate(interior):
            if weight == 4 and index + 1 == len(interior):
                break
            work["prefix_checks"] += 1
            prefix = ends + (1 << first)
            after = possible_positions(n - prefix * ends, terms - 6)
            if after is None:
                continue
            positions, residual_weight = after
            available = [j for j in interior if j in positions and j + h in positions]
            work["partner_checks"] += 1
            room = sum(j + first in positions for j in available)
            if residual_weight + 6 > weight * (2 + room):
                continue
            if weight == 3:
                if test(prefix, partner_weight):
                    return work
            else:
                for second in available:
                    if second > first and test(prefix + (1 << second), partner_weight):
                        return work
    return work
