# How often the public coefficient square splits a balanced product

The coefficient test takes one integer square root. It exactly factors 552,911 = 719 × 769 at the public scale 16. Over **all** products of distinct 1,024-bit primes with 2,048-bit product, fewer than one pair in $2^{991}$ gives a proper gcd from either output. This includes outputs used even after the coefficient fails its square check. The denominator counts each pair once, with its smaller prime first. [Readout theorem](../PrimeFactors/BinarySplitScaleReadout.lean) · [Population bound](../PrimeFactors/BinarySplitScalePopulation.lean)

For odd $N$, let $B$ be the largest power of two dividing $N+1$, set $g=(N+1)/B$, and take the least nonnegative residue $d=-g\bmod B$. The coefficient $c=(g+d)/B$ is a positive integer. Put $s=\lfloor\sqrt{d^2+4c}\rfloor$, $A=\lfloor(s+d)/2\rfloor$, $C=\lfloor(s-d)/2\rfloor$. The two integer outputs are $AB+1$ and $CB-1$, with natural-number subtraction returning zero if $C=0$. The original construction used special coefficient bit patterns to compare a descending submask search with this public baseline. [Original construction and comparison](../experiments/binary_split_deficit_family.py)

For primes $20\le p<q<2p$, the discriminant is an exact square precisely when the factors have the form $p=CB-1$, $q=(C+d)B+1$, with $C>0$ and odd $0<d<B$ at some dyadic $B\ge2$. The product itself identifies that scale. The characterization covers unrestricted coefficients. Its proof tracks the rounding error $e=c-AC$. Integer division gives $N+(AB+1)=(AB+1)CB+eB^2$. Both prime factors are odd, so any proper gcd divides $e$. At $B\ge4$ the rounding bound $e\le\min(c,s)$ gives $e<p$. At $B=2$, the two outputs differ by four. A nonzero rounding error can yield a proper gcd precisely at gap eight. For example, on 557,993 = 743 × 751 the nonsquare gives 747 and 743. Ordinary Fermat takes one midpoint on each of these two small examples. [Exact classification](../PrimeFactors/BinarySplitScaleReadout.lean)

To count square hits, take $X=2^{1023}$ and write $B=2^k$. The first prime fixes $C$. For each $C$, the range of odd differences has at most $\min(B/2,X/B)$ choices. Small scales $k\le510$ also force $p\ge5X/4$. Otherwise $q<3X/2$ by the gap bound and $pq<2X^2$, below the requested product width. Summing the resulting rectangles and adding $X$ possible first primes for the gap-eight exception gives an upper bound smaller than $195X$. The unconditional lower bound on the eligible prime-pair population then gives the stated fraction. Prior carry-free radix studies use the unsigned base-$B$ digits of $N$ and different candidate sums. [Population proof](../PrimeFactors/BinarySplitScalePopulation.lean) · [Prime-pair denominator](../PrimeFactors/ChebyshevPrimeSample.lean) · [Earlier radix result](../PrimeFactors/UnrestrictedRadixNeighborhood.lean)

An exhaustive small check evaluates both gcds and tests the factor-side description independently for every eligible pair. All extra gcd hits have gap eight. Run `python3 -m experiments.binary_split_scale_population` to reproduce the table. [Census](../experiments/binary_split_scale_population.py)

| Factor bits | Eligible pairs | Exact square | Either gcd splits | Extra gcd hits |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 14 | 2 | 3 | 1 |
| 8 | 148 | 13 | 15 | 2 |
| 10 | 1,718 | 47 | 54 | 7 |
| 12 | 19,546 | 142 | 166 | 24 |
| 14 | 228,713 | 730 | 800 | 70 |
