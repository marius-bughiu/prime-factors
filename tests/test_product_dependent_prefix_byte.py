import unittest

from experiments.regulator_trace_controls import jacobi


def short_sites(n):
    width = 64
    positions = {1, 2, 4, 5, 6}
    while width < 128 or n % width == 9:
        positions = {2*j for j in positions} | {1, width//8+1}
        width *= 2
    return width, sorted(positions | {5*(width//128)})


class ProductDependentPrefixByteTests(unittest.TestCase):
    def test_direct_readings_and_all_compatible_factor_residues(self):
        for p, q, expected_width in ((5, 61, 128), (137, 193, 128), (257, 521, 512), (3, 1283, 512)):
            n = p*q
            width, positions = short_sites(n)
            self.assertEqual(width, expected_width)
            self.assertEqual(max(positions)*32, 3*width)
            cutoffs = [j*n//width for j in positions]
            wanted = set(cutoffs)
            parity = {0: 0}
            total = 0
            for i in range(1, max(cutoffs)+1):
                total += jacobi(i, n)
                if i in wanted:
                    parity[i] = total%2
            observed = [parity[t] for t in cutoffs]
            public = max(256, width)
            answers = set()
            for a in range(1, public, 2):
                b = n*pow(a, -1, public)%public
                bits = [(j*a*b//width + j*a//width + j*b//width)%2 for j in positions]
                if bits == observed:
                    s = a+b
                    answers.add((s if s%8 == 2 else -s)%256)
            s = p+q
            self.assertEqual(answers, {(s if s%8 == 2 else -s)%256})
