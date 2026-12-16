from collections import Counter
import unittest

from experiments.tilted_moments import budget, compare, control, price
from experiments.tilted_periods import build
from experiments.tilted_pivot import shell_counts
from experiments.wide_modulus import values_at


class TestTiltedMoments(unittest.TestCase):
    def test_search(self):
        factors, work, _, hits = control()
        self.assertEqual(factors,[103000039,111000007])
        self.assertEqual(hits,[(718,111000007)])
        self.assertEqual((work['giant_roots'],work['evaluation_gcds']), (124,537))
        self.assertEqual((work['packed'],work['prior_packed']), (551,3100))
        self.assertEqual((work['packed_outputs'],work['prior_packed_outputs']), (15322,28331))
        self.assertEqual((work['packed_input_bytes'],work['prior_packed_input_bytes']),
                         (228562,442695))
        for k,v in price(shell_counts((7,11)),[11,6,1],124).items():
            self.assertEqual(work[k],v,k)

    def test_shapes(self):
        for cells, widths in (([1],[1]),([2],[1]),([3,5],[2,1]),([1,1,7],[7,4,2]),
                              ([1,10,4],[12,3,3]),([6,1,2],[9,4,1])):
            for n,q in ((15,0),(35,5),(101,3)):
                rows, expected = {},{}
                M = sum(cells)
                i = 0
                for a,w in zip(cells,widths):
                    for _ in range(a):
                        # Repeated points and a zero root are allowed.
                        x = (i%4)**2 % n
                        rows.setdefault(w,[]).append((i,x))
                        for j in range(w):
                            expected[i+j*M] = x*pow(q,j,n)%n
                        i += 1
                root = build(rows,q,M,n,Counter())
                d = len(expected)
                for degree in (0,1,d//2,d-1,d,d+1,2*d+1):
                    work = Counter()
                    f = [(3+i*i)%n for i in range(degree)]+[1]
                    found = dict(compare(f,root,n,work))
                    self.assertEqual(found,dict(zip(expected,values_at(f,list(expected.values()),n))))
                    for k,v in price(cells,widths,degree).items():
                        self.assertEqual(work[k],v,(k,cells,widths,degree))

    def test_full_size(self):
        b,work = budget()
        self.assertTrue(599*b < 100*work['prior_packed'] < 601*b)
        self.assertTrue(99*b < 100*work['packed'] < 101*b)
        self.assertTrue(1246*b < work['packed_outputs'] < 1247*b)
        self.assertTrue(4125*b < work['prior_packed_outputs'] < 4126*b)
        self.assertEqual(work['prior_query_mults'], work['query_mults'])
