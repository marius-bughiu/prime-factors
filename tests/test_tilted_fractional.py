from collections import Counter
import json
from itertools import combinations
from math import prod
from pathlib import Path
import unittest

from experiments.tilted_direct_shift import missing_table
from experiments.tilted_fractional import (
    K, PLAN, Q, SELECTED, baby_price, certificate, generate, histogram,
    pattern, replay, row_shape, shifted, table_data, width,
)
from experiments.tilted_lifted import certificate as previous, images
from experiments.tilted_orientation import public_rows


def score(y,theta,selected,lifts,phase):
    total,seek=0,True
    for r in sorted(selected,reverse=True):
        x=(y-(theta if r in phase else 0))%(r*r if r in lifts else r)
        sq,keep=images(r,r in lifts,r in lifts and r%4==3)
        if seek and r%4==3:
            seek=x not in sq
            total+=int(seek)
        else:
            total+=int(x not in keep)
    return total


class TiltedFractionalTests(unittest.TestCase):
    def test_exact_histogram_and_sparse_union(self):
        for selected,lifts,phase,outside in (
                ((7,5),(7,),(5,),(11,)), ((13,7,5),(7,),(13,5),()),
                ((11,7,5),(),(5,),(17,))):
            M=prod(selected)
            R,k,prefixes,steps=pattern(selected,lifts,phase,outside)
            ws=list(range(len(selected)+1,0,-1))
            plan=[(j,j+1,w) for j,w in enumerate(ws)]
            data=table_data(selected,lifts,outside,phase)
            prices=histogram(M,ws,R,k,prefixes,steps)
            self.assertLessEqual(sum(prices),k*baby_price(selected,plan,data=data))
            self.assertEqual(len(list(prefixes())),data['prefixes'])
            for theta in range(k):
                actual=list(generate(M,ws,R,k,prefixes,steps,theta))
                dense=[y for y in range(M*ws[0]) if all(y%r for r in outside)
                       and y<M*ws[score(y,theta,selected,lifts,phase)]]
                self.assertEqual(sorted(actual),dense)
                self.assertEqual(prices[theta],len(dense))

    def test_drop_for_every_failure_subset_and_group_end(self):
        selected,lifts,outside,phase=(13,11,7,5),(13,7),(17,),(5,)
        data=table_data(selected,lifts,outside,phase)
        M,q=data['period'],data['q']
        for d in range(len(selected)+1):
            for bad in combinations(selected,d):
                for j in range(d,len(selected)+1):
                    active,pivot=row_shape(prod(bad),selected,lifts,j)
                    self.assertFalse(set(active)&set(bad))
                    self.assertEqual(len(active)+j,len(selected))
                    self.assertEqual(pivot,next((r for r in active if r%4==3),None))
                    p=17*prod(r*r if r in lifts else r for r in active)
                    self.assertLessEqual(p*data['drop'][j],M*q)
                    for c in (1,2,7,133):
                        for D in (0,1,p-1,p,3*p+5):
                            cap=M*width(M,D,q,data['drop'][j],c)
                            step=cap if c==1 else cap//p*p
                            self.assertLessEqual(D+p,c*step)

    def test_real_rows_recompute_the_pivot_after_padding(self):
        selected,lifts,phase=(11,7,5),(11,),(5,)
        missing={17:missing_table(17)}
        trials=changes=0
        for p,q in ((49660561,54378113),(50500001,51600037),
                    (52310057,57420053),(49660561,54360029)):
            n=p*q
            L,H,rows=public_rows(n,selected,2**26,Counter(),hexagon=True)
            for x,y in ((p,q),(q,p)):
                for a,t,C in rows:
                    i,rem=divmod(a*x+t*y-C,L)
                    if rem or not 0<=i<=2*H-2 or (a*x-t*y)%385:
                        continue
                    d=sum(a%r==0 for r in selected)
                    original=row_shape(a,selected,lifts,d)[1]
                    for j in range(d,4):
                        active,pivot=row_shape(a,selected,lifts,j)
                        changes+=int(pivot!=original and pivot is not None)
                        for theta in range(5):
                            sign,F,P=shifted(n,a,t,C,2*H-2,385,active,pivot,
                                             lifts,phase,theta,missing)
                            z,rem=divmod(sign*(a*x+t*y)-F,L)
                            self.assertEqual(rem,0)
                            self.assertTrue(0<=z<2*H-2+P and z%17)
                            self.assertLessEqual(score(z,theta,selected,lifts,phase),j)
                            trials+=1
        self.assertGreater(trials,40)
        self.assertGreater(changes,0)

    def test_price(self):
        total,data=certificate()
        self.assertEqual(total,data['babies']+data['giants'])
        self.assertEqual(data['babies'],baby_price(SELECTED,PLAN))
        self.assertEqual(data['prefixes']*K*17,16*data['period']*Q)
        self.assertLess(data['prefixes'],2**388)
        self.assertLess(10000*total,9609*previous()[0])

    def test_repeated_full_modulus_hit(self):
        fixture=Path(__file__).resolve().parents[1]/'benchmarks'/'tilted-fractional.json'
        case,=json.loads(fixture.read_text())
        factors,work,hits=replay(int(case['n']))
        self.assertEqual(list(map(str,factors)),case['factors'])
        for key in ('phase','prefixes','budget','rows','free_extras','order_gcds',
                    'babies','giants','pair_gcds','quadratics'):
            self.assertEqual(work[key],case[key])
        self.assertEqual([x[6:9] for x in hits],[(0,912,912),(1,79,912)])
        self.assertTrue(all(x[-1] and x[-2]==int(case['n']) for x in hits))
