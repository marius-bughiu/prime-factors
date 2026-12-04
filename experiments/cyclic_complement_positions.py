"""Reproduce the cyclic pair counts for the project’s synthetic complement fixtures."""

from itertools import combinations

from experiments.sparse_complement_positions import positions


def cyclic_mask(residue, width, terms):
    """Bit mask of allowed pair sums, or None when this row is impossible."""
    whole = (1 << width) - 1
    if terms == 0:
        return whole if residue == 0 else None
    if terms >= width:
        return whole
    if residue == 0:
        return None
    deficit = terms - bin(residue).count("1")
    if deficit < 0:
        return None
    allowed = 0
    for distance in range(deficit + 1):
        allowed |= (residue >> distance) | (residue << (width-distance))
    return allowed & whole


def supported_distances(mask, width, partners):
    """Unoriented cyclic distances supporting the required number of shared shifts."""
    distances = []
    for delta in range(1, width//2 + 1):
        shifted = (mask >> delta) | (mask << (width-delta))
        if bin(mask & shifted).count("1") >= partners:
            distances.append(delta)
    return distances


def row_candidates(low, residue, width, weight, work):
    """Yield each surviving support once, regardless of how many partner weights pass."""
    rules = {}
    initial = {}
    own = set()
    needed = weight - 1
    for partner_weight in range(1, 5):
        partners = partner_weight - 1
        prior = positions(low, width, weight*partner_weight)
        if prior is None or len(prior) < max(needed, partners):
            continue
        allowed = cyclic_mask(residue, width, needed*partners)
        if allowed is None:
            continue
        prior_mask = sum(1 << j for j in prior)
        # The bit at j survives if the cyclic sum i+j is allowed.
        rules[partners] = {
            i: prior_mask & ((allowed >> i) | (allowed << (width-i))) for i in prior
        }
        work["prepared_masks"] += len(prior)
        initial[partners] = prior_mask
        own.update(prior)
    ordered = sorted(own)

    def extend(prefix, start, live):
        if len(prefix) == needed:
            yield prefix
            return
        stop = len(ordered) - (needed-len(prefix)) + 1
        for index in range(start, stop):
            i = ordered[index]
            remaining = {}
            work["prefix_checks"] += 1
            for partners, mask in live.items():
                work["partner_checks"] += 1
                if i not in rules[partners]:
                    continue
                intersection = mask & rules[partners][i]
                if bin(intersection).count("1") >= partners:
                    remaining[partners] = intersection
            if remaining:
                yield from extend(prefix + (i,), index + 1, remaining)

    if initial:
        yield from extend((), 0, initial)


def measure(n):
    """Apply both residue constraints at the inferred balanced width."""
    if n <= 1 or n % 2 == 0:
        raise ValueError("Expected an odd product greater than one")
    width = (n.bit_length() + 1)//2
    radix = 1 << width
    low, residue = n % radix, n % (radix-1)
    work = dict(prepared_masks=0, prefix_checks=0, partner_checks=0, divisions=0,
                divisions_by_weight=[0]*4, factor=None, cofactor=None)
    for weight in range(1, 5):
        for chosen in row_candidates(low, residue, width, weight, work):
            candidate = radix-1-sum(1 << i for i in chosen)
            if candidate <= 1:
                continue
            work["divisions"] += 1
            work["divisions_by_weight"][weight-1] += 1
            other, remainder = divmod(n, candidate)
            if remainder == 0 and other.bit_length() == width and bin(radix-other).count("1") <= 4:
                work.update(factor=candidate, cofactor=other)
                return work
    return work


def visible_rank(n, factor):
    """With a supplied factor, count its lexicographic position at its exact weight."""
    width = (n.bit_length() + 1)//2
    radix = 1 << width
    if factor <= 1 or factor % 2 == 0 or factor.bit_length() != width or n % factor:
        raise ValueError("Expected an odd divisor of the inferred width")
    low = n % radix
    visible = [i for i in range(1, width-1) if low & (1 << i)]
    complement = radix-factor
    shape = tuple(i for i in range(1, width-1) if complement & (1 << i))
    return next((rank for rank, choice in enumerate(combinations(visible, len(shape)), 1)
                 if choice == shape), None)
