# A six-sided choice of weights

The search uses a weighted sum $ap+tq$ to locate two unknown factors of $N=pq$. When the weights are similar, both can be relatively large. When they differ, the search needs a tighter limit on their size. A hexagon captures this tradeoff. The [midpoint radix bound](hexagonal-weight-bound.md) used a related six-sided region to select a radix. Here the modulus stays fixed and the new coefficients bound the length of a search interval.

For the squarefree modulus $m=307\#/6$ and a 2,048-bit product of two 1,024-bit primes, this choice reduces the guaranteed number of signed positions in every search interval by **19.11%** compared with the [39/40 tilt](../PrimeFactors/TiltedUnordered.lean). It covers both orders of the factors. One can find a pair of weights by testing at most four reduced lattice directions. After counting rows that lose local tests, the combined budget for the two tables falls by **4.96%**. It still allows about $2^{403.34}$ entries. The large search remains impractical.

[Lean geometry and row proof](../PrimeFactors/TiltedHexagon.lean) · [Direction generator](../experiments/tilted_hexagon.py)

## Finding weights without knowing a factor

Take $P=2^{1024}$, $P^2\le2N$, $0<p,q\le P$, and check that $\gcd(N,12m)=1$. For a candidate unit remainder $j\bmod m$, choose $s$ by $Ns\equiv j^2\bmod m$ and $Ns\equiv-1\bmod12$. The [earlier derivation](tilting-the-factor-sum.md) shows that $t\equiv sa\bmod12m$ determines a single public residue for $ap+tq$ modulo $L=24m^2$ whenever $p\equiv j\bmod m$. These choices use only $N$ and the lane being tested.

The slope $s$ is odd, so every such pair has integer coordinates $c=(a+t)/2$ and $d=(a-t)/2$. Use

$$
R=\left\lceil\sqrt{3m/16}\right\rceil,\qquad
|d|\le2R,\qquad |c|+8|d|\le24R .
$$

Write $s=2h+1$. The lattice condition becomes $hc+(h+1)d\equiv0\bmod6m$. To find a nonzero solution by counting, consider the half-sized hexagon with $-R\le d<R$ and $|c|+8|d|\le12R$. For each $i=0,\ldots,R-1$, the lines $d=i$ and $d=i-R$ contain $32R+2$ points in total. Thus $R(32R+2)>6m$ points map into $6m$ possible residues. Subtract two distinct ones with equal labels. The difference meets both bounds. Its first weight $c+d$ cannot vanish since that would force $12m\mid t$ with $|t|\le4R<12m$, hence both weights zero. Negate the pair if necessary so $a>0$. No sign assumption on $c$ is needed.

## Four candidates suffice

There is no need to enumerate that half-hexagon. In $(c,d)$ coordinates start from

$$
((1+s)/2,(1-s)/2),\qquad (6m,-6m).
$$

These correspond to $(a,t)=(1,s),(0,12m)$, a basis for the required congruence. Use Gauss reduction with squared norm $c^2+64d^2$. Swap to put the shorter basis vector first. Subtract from the second vector the nearest integer multiple of the first along its projection. If the result is shorter, swap and repeat. These operations preserve the entire lattice.

The hexagon contains the ball of radius $16R$ and lies in the ball of radius $24R$ for this norm. When the first reduced vector misses the hexagon, its squared norm $U$ is at least $(16R)^2$. Every witness then has squared norm at most $(24R)^2<3U$. The [four-vector lemma](../PrimeFactors/MidpointWeightLattice.lean) restricts both basis coordinates to $-1,0,1$. Up to a common sign the only nonzero possibilities are the two basis vectors, their sum and their difference.

For the cost, suppose a swap changes the first squared norm from $U$ to $V$. The doubled mixed product $T$ satisfies $|T|\le U$. If $2V\ge U$, the next reduction must stop, since $U-kT+k^2V\ge V$ for every integer $k$. Thus every swap except possibly the last more than halves the norm. The initial shorter norm is at most $65(6m)^2$. The bit length of that bound plus one gives at most **823 nearest-integer divisions per distinct slope**, including the final one. Testing a candidate costs two absolute-value inequalities. The number of slopes still has to be charged. With this squarefree $m$, the unit squares give at most $\varphi(m)/2^{61}$ slopes.

For $m=521$ and $s=691$, the radius is 10. After two divisions, the first reduced vector $(12,-21)$ misses the bound on $d$. The second, $(154,-9)$, works and gives $(a,t)=(145,163)$. Running **python3 -m experiments.tilted_hexagon** checks this case and 81,114 odd slopes at small moduli, then computes the large parameters by integer arithmetic.

## Bounding both orders at once

Use the public upper endpoint $U=\max(aN+tP^2,aP^2+tN)$. Put $G=(P-p)(P-q)$. Subtracting $P(ap+tq)$ from the second endpoint gives

$$
(P-p)(Pa-tq)=cG+d(P-p)(P+q).
$$

The first endpoint similarly gives $cG-d(P-q)(P+p)$. At least one loss is nonnegative because $a>0$ and either $t\le a$ or $a\le t$. For the upper bound replace $c,d$ by their absolute values and treat the two orders symmetrically.

In the first quadrant the largest relevant vertices are $(24R,0)$ and $(8R,2R)$. Their respective inequalities reduce to

$$
1200(P-p)(P-q)\le103P^2,\qquad
100(P-p)(5P-3q)\le103P^2.
$$

Multiply by $p$ and use $2pq\ge P^2$. The two remaining quadratics have coefficients $(1200,-1697,600)$ and $(500,-547,150)$ in $p,P$. Their discriminants are $-191$ and $-791$. Interpolating with weights $2R-|d|$ and $|d|$ gives

$$
0\le U-P(ap+tq)\le(103/50)RP^2.
$$

Use $W=\lfloor103RP/(50L)\rfloor$ and $H=1+\lceil W/2\rceil$. The existing centering rule puts every possible match at $C+Li$ with $|i|<H$. The signed schedule can start at $C-L(H-1)$ and use $2H-1$ nonnegative positions. At full size this count is about $0.808894$ times the previous one.

## Charging the sloping edges

The hexagon implies $0<a\le24R$, $|t-a|\le4R$, $7(a-t)\le2(24R-a)$ and $9(t-a)\le2(24R-a)$. Split $a$ into $b$ equal slices, open on the left and closed on the right. On slice $i$ starting at zero, the permitted $t$ interval has length at most $R s_i/(63b)$ with

$$
s_i=1512+\min(252b,336(b-i-1))+\min(252b,432(b-i)).
$$

Indeed the two bounding functions of $a$ are increasing. Evaluate the lower one at the left endpoint and the upper one at the right. The widths decrease as the index increases.

As in the [smoothed count](smoothing-the-tilted-row-count.md), let $D$ be the content divisor and $c_1,c_2$ the two assigned divisors. Up to the end of slice $i$, the number of positive $a/(Dc_1)$ values is at most $(i+1)24R/(bDc_1)$. Weighting by the decreasing widths and summing by parts gives the area term $Q/(D^2c_1c_2)$ with

$$
Q=\left\lceil\frac{24R^2\sum_i s_i}{12\cdot63b^2}\right\rceil .
$$

The 12 comes from the step of the allowed $t/(Dc_2)$ progression. Its endpoint term is charged once per positive first coordinate, at most $24R/(Dc_1)$ in total. There are still at most $12b$ rectangles before smoothing.

Lean checks the pigeonhole witness, the four-candidate bound under the reduced-basis conditions, the last-swap inequality, the two endpoint estimates, the public row theorem and the scaled slice bounds. The Python implementation of reduction, the iteration count inferred from halving, and the generation of the group bounds are separate from those kernel checks.

## Cost of the two tables

Let $X_i$ count the positive integers $x$ for which $a=Dc_1x$ is in slice $i$. Although a single slice can get more integers than its share of the area, every prefix satisfies

$$
bDc_1\sum_{i<k} X_i \le k\cdot24R .
$$

Multiply each such inequality by the drop in width at its right edge and add the last, nonnegative width times the full count. This gives
$bDc_1\sum_i X_i s_i\le24R\sum_i s_i$. In particular no rounding allowance per slice is needed for the area term. For 28 slices the widths sum to 305,712 in the scaled units. [Lean checks the weighted inequality and the group arithmetic](../PrimeFactors/TiltedSliceMass.lean).

Use the [same two sign cases](one-ordering-and-a-smaller-shared-table.md), including the full allowance for ties. Opposite remainders give the same public slope, so the deterministic direction is the same. The unit slope and $0<a< m$ exclude $t=0$. Negative $t$ is allowed by the [rectangle count](counting-exceptional-tilted-rows.md). Keep the 56 primes from 19 through 307, smoothing denominator 12, [six-prime correction](six-large-primes-in-the-error-bound.md) and up to eight comparison primes. The number of complete periods needed after allowing all shifts falls from 6,284,644 to 5,083,610.

| Quantity | Base-two logarithm of the budget |
| --- | ---: |
| Shared powers | 401.575689 |
| Row-dependent powers | 402.836277 |
| Both tables together | 403.339498 |
| Both tables after rounding up 21 groups for Lean | 403.339499 |
| [Previous rounded bound](one-ordering-and-a-smaller-shared-table.md) | 403.412875 |
| [Original folded bound](tilting-the-factor-sum.md) | 406.778185 |

The rounded budget is smaller than the original folded bound by a factor of 10.84. This is a comparison of upper bounds. The [integer driver](../experiments/tilted_hexagon_budget.py) regenerates all 21 groups and checks their agreement with Lean. The derivation from possible weights to the four polynomial products still uses the paper argument in the linked notes.

The table total excludes setup and evaluation. The [remainder traversal](tilted-orbits.md) still produces about $2^{402.56}$ starting rows at full size. It uses 8,516 digit inverses, 61 CRT coefficients and fewer than 1.004 digit choices per output over the traversal. Compute $R$ once. Cache the direction for each square remainder, charging the divisions above. The search must also form and merge triples, compute up to 56 local shifts per record, generate powers, evaluate the comparison polynomial and resolve hits. The [450-base order check](letting-either-factor-come-first.md) still covers the padded length. Its bounds remain fewer than $2^{216}$ power positions, fewer than $2^{215}$ trial-divisor positions and at most 241,650 stripping probes, with up to $2^{397}$ possible sums in the alternative branch.

## A reproducible small comparison

Use $P=2^{26}$, $m=385$ and tests at 11 and 7. Take the first eight primes above 50,500,000 and the first eight above 51,600,000. For all 64 cross-products, give each search the product and the same public parameters. Both recovered every pair using base 2. Neither required a retry. The small comparison uses all pairwise gcds, so these numbers measure different work from the full-size table budgets.

| Work over the 64 products | Previous weights | Six-sided weights |
| --- | ---: | ---: |
| Starting rows | 7,712 | 7,712 |
| Distinct weight computations | 1,920 | 1,920 |
| Continued-fraction or Gauss divisions | 12,168 | 7,705 |
| Order checks | 34,496 | 29,568 |
| Table entries across both lists | 35,498 | 30,508 |
| Direct pairwise gcds | 3,795,780 | 2,987,268 |
| Quadratic recovery attempts | 37 | 43 |

For $N=2,605,826,160,100,517$, the retained remainder is 122. The hit satisfies

$$
89\cdot51,600,517+83\cdot50,500,001
=7,947,957,096+24\cdot385^2\cdot235 .
$$

The small search used 120 starting rows, 30 directions, 127 Gauss divisions, 100 distinct triples, 462 order checks and 40,680 pairwise gcds. The separate benchmark checks the two primes and their product using the standard certificate path. [Tests](../tests/test_tilted_hexagon.py) also cover a true negative sum, $6\cdot499-18\cdot347=-3252$. A gcd hit in a padded position may still give a divisor. The coverage check uses the true index in the interval.

Run **python3 -m experiments.tilted_hexagon_budget** to repeat the geometry checks, full-size count and small searches.
