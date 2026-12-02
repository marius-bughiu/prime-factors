import unittest
from collections import defaultdict
from itertools import combinations, product

from experiments.odd_prefix_collision_population import census


def enumerate_directly(d, h):
    """Enumerate all ordered pairs, all bit tuples, and all full-profile pairs."""
    half = d // 2
    sites = d // h
    fibers = defaultdict(list)
    by_product = defaultdict(dict)
    for a, b in product(range(1, d), repeat=2):
        bits = tuple(((j * a % d) + (j * b % d)) % 2 for j in range(1, half + 1))
        orbit = frozenset(((a, b), (b, a), (d - a, d - b), (d - b, d - a)))
        r = a * b % d
        fibers[r, bits[:sites]].append(orbit)
        if len(set(bits)) == 2:
            by_product[r][orbit] = bits

    ambiguous = [k for k, members in fibers.items() if len(set(members)) > 1]
    longest = None
    for words in by_product.values():
        for left, right in combinations(words.values(), 2):
            common = next(i for i, (x, y) in enumerate(zip(left, right)) if x != y)
            longest = common if longest is None else max(longest, common)
    return {
        "width": d,
        "fraction_denominator": h,
        "sites": sites,
        "ordered_rows": sum(map(len, fibers.values())),
        "ambiguous_ordered_rows": sum(len(fibers[k]) for k in ambiguous),
        "ambiguous_rows_on_constant_prefixes": sum(
            len(fibers[k]) for k in ambiguous if len(set(k[1])) <= 1
        ),
        "public_products_with_ambiguity": len({r for r, _ in ambiguous}),
        "max_unsigned_classes_in_a_fiber": max(len(set(m)) for m in fibers.values()),
        "ordered_collision_energy": sum(len(m) ** 2 for m in fibers.values()),
        "longest_nonconstant_common_prefix": longest,
    }


class OddPrefixCollisionPopulationTests(unittest.TestCase):
    def test_packed_matches_direct_enumeration(self):
        for d in (3, 5, 13, 23, 31, 37):
            for h in (2, 3, 4, 5, d + 1):
                with self.subTest(d=d, h=h):
                    self.assertEqual(census(d, h), enumerate_directly(d, h))

    def test_input_domain(self):
        for d, h in ((1, 2), (9, 3), (16, 5), (4099, 4), (13, 1)):
            with self.subTest(d=d, h=h), self.assertRaises(ValueError):
                census(d, h)


if __name__ == "__main__":
    unittest.main()
