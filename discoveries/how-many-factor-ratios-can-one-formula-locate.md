# How many factor ratios can one formula locate?

Suppose the last 1,024 bits of a product choose a formula from a table. Each entry can contain two polynomials with arbitrary real coefficients. The formula evaluates both on the **entire** product and divides their values. Even if both degrees reach $2^{28}$, fewer than one in $2^{195}$ eligible prime pairs have their ratio inside the predicted interval of width $2^{-683}$. This counts all distinct $p<q$ of 1,024 bits whose product $N=pq$ has 2,048 bits, with equal weight per pair. [Lean statements](../PrimeFactors/QuotientStripSuffixBounds.lean) · [Prime population](../PrimeFactors/MixedPrefixSample.lean)

| Trailing product bits available to select the formula | Whole-product rational formula | Table giving a fixed interval per ending |
|---:|---:|---:|
| Up to 512 | $<2^{-579}$ | $<2^{-610}$ |
| Up to 1,024 | $<2^{-195}$ | $<2^{-226}$ |
| Up to 1,280 | $<1/8$ | $<2^{-34}$ |

Both columns bound the fraction of pairs whose ratio is located. In the right column, each ending chooses a single fixed interval whose position can be fitted using the entire population. A hit means $L(N)\le q/p\le L(N)+2^{-683}$. A zero denominator counts as a miss. The chosen width has a specific use in the Lehman search. A supplied clue this narrow leaves at most three reduced weight pairs for a successful square. Computing factors by another route or predicting a coarser interval falls outside the claim. [Ratio precision and the three remaining possibilities](how-precise-must-a-factor-ratio-be.md)

## How many pairs can share a product ending?

For a small example, $17\cdot23=391$ and $41\cdot47=1,927$ both end in the byte 135. Both prime pairs lie in the square $[0,48)\times[0,48)$. Counting all natural-number pairs in that square gives twelve ordered pairs with product congruent to 135 modulo 256. These two products were selected to exhibit the ambiguity. The full predictor can also use their different numerical values. [First prime-factor fixture](../benchmarks/cases.json) · [Second product and independent checks](../experiments/quotient_strip_lift_occupancy.py)

More generally, take $h=2^k$ for $k\ge1$ and fix an odd product residue modulo $h^2$. In any translated half-open rectangle of side lengths $hA,hB$, the number of pairs of natural numbers with that residue is at most

$$\frac{h}{2}+\left\lfloor\frac{40AB}{3}\right\rfloor,\qquad A,B<h,\quad AB<h.$$

To see the geometry, write the coordinates as $u+hi,v+hj$. Fixing the odd digit $u$ determines $v$ modulo $h$. Expanding the product gives a linear congruence for the remaining digits $i,j$. Any triangle of solutions in this digit class has a determinant divisible by $h$, and the box bounds its absolute value by $AB<h$. The determinant must vanish, so the points lie on one line. If there are $s+1$ of them, two differ by at most $\lfloor A/s\rfloor$ and $\lfloor B/s\rfloor$ in the two coordinates simultaneously. The number of digits $u$ admitting such short differences is limited by a quadratic congruence. Summing those counts gives the bound above. [Short differences on a line](../PrimeFactors/QuotientStripCollinearPacking.lean) · [Counting admissible digits](../PrimeFactors/QuotientStripLiftDirections.lean) · [Rectangle bound](../PrimeFactors/QuotientStripLiftOccupancy.lean)

The finite replay covers 169,040 small squares and 1,368 additional rectangles at $AB=h$. It enumerates every coordinate pair directly in 1,528 cases as an independent check. Its boxes use inclusive endpoints. Just above the threshold, take $h=8$, residue 11 modulo 64, and the box $[1,25]\times[3,27]$. The points $(1,11),(17,27),(25,3)$ have the same first digit modulo eight and satisfy the congruence, but their determinant is $-512$. Thus extending the collinearity argument to larger boxes requires another hypothesis. [Experiment, parameters and counterexample](../experiments/quotient_strip_lift_occupancy.py) · [Recorded counts](../benchmarks/quotient-strip-lift-occupancy.json)

The collinearity proof also covers $AB=h$. In a nondegenerate triple from a single digit class, ordering by the first coordinate and using distinct second coordinates makes the determinant's absolute value strictly less than $AB$. In a half-open physical box of widths $W,H$, points in one digit class have spans at most $\lfloor(W-1)/h\rfloor,\lfloor(H-1)/h\rfloor$. Taking account of both endpoints reduces the previous bound for the 512-bit-ending rectangle by exactly $40(7\cdot2^{124}-1)/3$ pairs. At $h=8$, the three digit points $(0,0),(1,3),(3,1)$ give determinant $-8$ at area 9. This pins down the cutoff for this collinearity argument. [Sharp determinant inequality](../PrimeFactors/QuotientStripLiftDirections.lean) · [Translated-box count](../PrimeFactors/QuotientStripLiftOccupancy.lean)

## From rectangles to a prediction bound

On a stretch of products where the formula increases or decreases, group inputs by their product and predicted ratio using two grids. As the product increases, the first grid index increases or stays put, and the second moves in only one direction. This bounds the number of cells visited. For successful predictions in one cell, the identities $p^2=N/(q/p)$ and $q^2=N(q/p)$ place **both** primes in a small rectangle. Each cell also has a fixed product ending. The rectangle theorem bounds how many successes it can contain. Summing over the cells, the monotone pieces of each rational formula and the odd endings gives the fractions above. The proof uses unconditional bounds on a finite prime population. [Cell sizes and coverage calculation](../PrimeFactors/QuotientStripSuffixCurve.lean) · [Numerical specializations](../PrimeFactors/QuotientStripSuffixBounds.lean)
