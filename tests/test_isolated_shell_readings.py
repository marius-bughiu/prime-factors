import unittest
from itertools import combinations
from math import isqrt

from experiments import isolated_shell_readings as shells


class IsolatedShellTests(unittest.TestCase):
    def test_sieve_preserves_axes_diagonal_and_strict_shell(self):
        strict, edge, work = shells.shell_sieve(512)
        for n in range(513):
            public = [(a, isqrt(n-a*a)) for a in range(isqrt(n//2)+1)
                      if isqrt(n-a*a)**2 == n-a*a]
            self.assertEqual(strict[n], sum(0 < a < b for a, b in public), n)
            self.assertEqual(strict[n]+edge[n], len(public), n)
        self.assertEqual(work['coordinate_pair_writes'], sum(strict)+sum(edge))
        # At 65 the represented neighbor 64 is an axis point. At 50 the
        # diagonal (5,5) and the strict point (1,7) belong to the same shell.
        self.assertEqual(tuple((strict[n], edge[n]) for n in (0, 50, 64, 65)),
                         ((0, 1), (1, 1), (0, 1), (2, 0)))
        self.assertEqual(shells.neighbor_counts(65, 1, strict, edge), (1, 1))

    def test_local_square_oracle_matches_composite_exhaustion(self):
        primes = (5, 7, 11, 13, 17, 19, 23, 29)
        for p, q in combinations(primes, 2):
            n = p*q
            residues = {r*r % n for r in range(n)}
            left, right = shells.prime_answers(p), shells.prime_answers(q)
            self.assertEqual((left[0] and right[0], left[1] and right[1]),
                             (n-1 in residues, 2 in residues))

    def test_complete_populations_and_matched_controls(self):
        receipt = shells.study()
        for width, census, sizes in zip((9, 10), receipt['census'], ((7, 1, 0), (18, 4, 0))):
            primes = [p for p in range(1 << (width-1), 1 << width)
                      if all(p % i for i in range(2, isqrt(p)+1))]
            products = [p*q for p, q in combinations(primes, 2) if p*q >= 1 << (2*width-1)]
            self.assertEqual(census['full_width_products'], len(products))
            for spec, row, size in zip(shells.WINDOWS, census['progressions'], sizes):
                residue, modulus, radius = spec
                self.assertEqual(sum(n % modulus == residue for n in products), size)
                self.assertEqual(row['prime_products'], size)
                self.assertEqual(row['product_neighbor_sites'], 2*radius*size)
                self.assertEqual(row['product_neighbor_representations'], 0)
                self.assertEqual(row['integer_nonempty_neighbor_shells'], 0)
                self.assertEqual(sum(row['minus_one_and_plus_two'].values()), size)
        positive, negative = receipt['controls']
        self.assertEqual(positive['strict_coordinates'], [[39, 880], [520, 711]])
        self.assertEqual(positive['nonnegative_shell_counts'], [0, 0, 2, 0, 0])
        self.assertEqual(negative['nonnegative_shell_counts'], [0, 0, 0, 0, 0])
        self.assertEqual((positive['sum_mod8'], negative['sum_mod8']), (2, 6))


if __name__ == '__main__':
    unittest.main()
