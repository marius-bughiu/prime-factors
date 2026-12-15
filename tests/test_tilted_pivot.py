"""Small independent exhaustive check of the reflected local abstraction."""
from collections import Counter
from itertools import permutations, product
from math import prod
import unittest

from experiments.tilted_pivot import orient, pivot_labels, scored_residues, shell_counts
from experiments.tilted_pivot_budget import certificate, example
from experiments.tilted_trace_schedule import local_images


def translated(p):
    sq = {x*x % p for x in range(p)}
    alt = {(1+x) % p for x in ((set(range(p))-sq) | {0})}
    return sq, alt


def study(ps):
    signs = [translated(p) for p in ps]
    all_labels = {}
    for types in product((0,1,2), repeat=len(ps)):  # 2 marks any failed coordinate
        reflect = next((t for t,p in zip(types,ps) if p%4==3 and t<2),0)
        images = [range(p) if t==2 else pair[t^(reflect if p%4==3 else 0)]
                  for p,t,pair in zip(ps,types,signs)]
        for label in product(*images):
            all_labels[label] = min(types.count(2), all_labels.get(label,len(ps)))
    assert len(all_labels)==prod(ps)
    hist = Counter()
    for label,minimum in all_labels.items():
        ordinary = adaptive = 0
        for p,(sq,alt),x in reversed(tuple(zip(ps,signs,label))):
            miss = int(x not in sq and x not in alt)
            if p%4==3:
                adaptive = ordinary if x in sq else 1+adaptive
            else:
                adaptive += miss
            ordinary += miss
        assert minimum == adaptive
        hist[adaptive] += 1
    return tuple(sum(hist[j] for j in range(k+1)) for k in range(len(ps)+1)), all_labels


class TiltedPivot(unittest.TestCase):
    def test_all_orders_and_failure_patterns(self):
        ps = (19,11,7,5)
        best,labels = study(ps)
        self.assertEqual(best, (1600,4320,6292,7180,7315))
        for order in permutations(ps):
            counts,_ = study(order)
            self.assertTrue(all(x<=y for x,y in zip(best,counts)))
        digits = list(scored_residues(local_images(ps)))
        self.assertEqual(len(digits), prod(ps))
        self.assertEqual({x for x,_ in digits},set(range(prod(ps))))
        for x,score in digits:
            self.assertEqual(labels[tuple(x%p for p in ps)],score)
        hist = Counter(t for _,t in digits)
        self.assertEqual(shell_counts(ps),[hist[j] for j in range(len(ps)+1)])

    def test_accidental_square_and_fallback(self):
        images = local_images([11,7])
        self.assertEqual(orient(110,10405687380,350,images),(-1,350,7))
        self.assertEqual(orient(77,0,350,images),(1,0,None))
        self.assertEqual(orient(1,1,350,local_images([5,13])),(1,0,None))
        # A failed 11 can contribute a square. The actual row's pivot is 7.
        self.assertEqual(dict(scored_residues(images))[0],0)
        self.assertEqual(shell_counts([11,7]),[30,32,15])
        self.assertEqual(len(set(pivot_labels(images,[6,3,1]))),291)
        self.assertIn(151,pivot_labels(images,[6,3,1]))

    def test_public_sign_and_recovery(self):
        factors,work,hits = example()
        self.assertEqual(factors,[50500001,51600037])
        self.assertEqual((work['pairs'],work['babies'],work['giants']),(34920,291,120))
        self.assertEqual(hits[0][-2],350-(151-33))
        self.assertEqual(110*sum(factors),10405687380+24*385**2*232)

    def test_budget(self):
        blocks,total,chosen,fixed,prior = certificate()
        self.assertEqual(len(blocks),15)
        self.assertLessEqual(chosen['records'],total)
        self.assertLess(total,fixed['records'])
        self.assertLess(1000*total,926*prior)
