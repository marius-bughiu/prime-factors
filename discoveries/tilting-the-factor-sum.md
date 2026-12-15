# Tilting the factor sum to shorten a shared search table

If one factor goes up, the other must go down. We can use the product to choose weights that make these two changes nearly cancel. Then the **weighted sum** moves through a narrower range than its separate terms suggest.

For a 2,048-bit product of two 1,024-bit primes, the [Lean calculation](../PrimeFactors/TiltedTraceScale.lean) puts the true pair in two lists with fewer than $2^{407}$ entries combined. The list shared across all remainders is less than a quarter the length of one explicit unshifted comparison list. Both lists are still far too large to construct. **The direct scan takes between $2^{811}$ and $2^{812}$ pairs.** That last figure is a cost of this implementation, not a lower bound for factoring.

## What we actually ran

The [experiment](../experiments/tilted_trace_band.py) used the same search and recovery code with two ways of choosing the weights. We fixed the modulus $m$ in each comparison and completed every row even after finding a divisor. The factor values entered the search only through the product. We used the known pairs afterwards to check the answers and to verify the predicted location of every match.

| Inputs | Modulus | Modular multiplications before | After tilting | Products with fewer / equal / more |
| --- | ---: | ---: | ---: | ---: |
| 168 products of two 17-bit primes | 7 | 233,686 | 84,438 | 168 / 0 / 0 |
| Same 168 | 35 | 188,924 | 144,898 | 161 / 0 / 7 |
| 255 products of a 17-bit and an 18-bit prime | 7 | 630,378 | 215,429 | 255 / 0 / 0 |
| Same 255 | 77 | 627,596 | 550,403 | 233 / 0 / 22 |

The first sample uses 24 evenly spaced indices into the list of 17-bit primes. We took every ordered-by-size pair whose product has 34 bits, including 13 squares. The cap was $P=2^{17}$. For the [existing 255-product sample](../experiments/collision_vertex_cohort.py), the primes lie in $(100000,100200)$ and $(159900,160100)$. Here $q<2p$ and we used $P=\lfloor\sqrt{2N}\rfloor$. The driver checks nine moduli for the second sample. The lowest aggregate multiplication counts among those settings were 381,784 unshifted at $m=35$ and 215,429 tilted at $m=7$. The samples are deterministic controls. They do not predict the running time on large random inputs.

The multiplication counts include squarings, other products in modular powering, the shared table recurrence and the products of differences. Other operations cost time too. Here is the full comparison for the 168 equal-width inputs at $m=7$.

| Operation | Unshifted | Tilted |
| --- | ---: | ---: |
| Integer square roots in setup | 336 | 336 |
| Initial gcds and tests for unit remainders | 1,344 | 1,344 |
| Small inverses and inverses of base 2 | 1,680 | 1,680 |
| Explicit setup quotients outside continued fractions | 1,848 | 2,688 |
| Continued-fraction quotients | 2,186 | 2,554 |
| Modular multiplications for powers | 43,678 | 43,292 |
| Shared table multiplications | 27,000 | 5,734 |
| Products of differences | 163,008 | 35,412 |
| Pairs compared | 164,016 | 36,420 |
| Row gcds | 1,008 | 1,008 |
| Extra gcds to resolve ambiguous rows | 8,127 | 3,130 |
| Exact discriminant square roots | 39 | 97 |
| Candidate divisions and divisibility tests | 152 | 352 |
| Cofactor divisions | 253 | 244 |

The setup also needs integer arithmetic and reductions to form the weights, residues and bounds. These are counts of selected operations, with no conversion into seconds. A smaller table can lose overall when powering costs rise.

## A public row for each possible remainder

Write $N=pq$, $p\le q\le P$ and $S=\lfloor\sqrt N\rfloor$. Choose $m$ coprime to 24 and check $\gcd(N,12m)$ first. In the stated large example $12m<N$, so a nonunit already gives a proper divisor. Try **all** invertible remainders $j$ modulo $m$. No clue about $p\bmod m$ is supplied.

In each row solve
$$
Ns\equiv j^2\pmod m,\qquad Ns\equiv -1\pmod {12}.
$$
Given a positive cap $K$, approximate $(Ps-S)/(12mP)$ by $z/a$ using the last continued-fraction convergent with denominator at most $K$. With $t=as-12mz$, this gives
$$
1\le a\le K,\qquad e=Pt-Sa,\qquad |e|\le E=\left\lfloor\frac{12mP}{K+1}\right\rfloor .
$$
If the expansion terminates early, its exact convergent gives zero error. Only one approximation is needed for each distinct $j^2\bmod m$.

The target is $T=ap+tq$. The congruence $tN\equiv aj^2\pmod m$ cancels the first-order change in $ap+tN/p$ around $p=j$. When $p\equiv j\pmod m$ this gives
$$
T\equiv aj+tN j^{-1}\pmod{m^2}.
$$
Also $12\mid a+tN$, $2\mid p-1$ and $24\mid p^2-1$. Consequently
$$
T-(a+tN)=(p-1)(a+tN)-tq(p^2-1)
$$
is divisible by 24. Combine the two residues to get one public $r$ modulo $L=24m^2$.

## How the product narrows the range

The key identity is
$$
a(PS+N)+eq-PT=a(P-q)(S-p).
$$
Since $2S\le p+q$, we have $0\le S-p\le q-S$. Set $D=P-S$ and $U=a(PS+N)+\max(eS,eP)$. The loss $U-PT$ is nonnegative. Put $x=P-q$ for $e\ge0$ and $x=q-S$ otherwise. Both signs give
$$
U-PT\le Kx(D-x)+Ex\le\frac{(KD+E)^2}{4K}.
$$
The last step completes a square. Paying the worst approximation error at the same time as the worst quadratic loss would overstate the width.

Let $W=\lfloor(KD+E)^2/(4KPL)\rfloor$, $H=1+\lceil W/2\rceil$ and
$$
C=r+L\left(\left\lfloor\frac{U-Pr}{PL}\right\rfloor-(H-1)\right).
$$
The [proof of coverage](../PrimeFactors/TiltedTraceBand.lean) gives $T=C+Li$ with $|i|<H$. The same center works for every possible factorization in the row. A larger uniform $H$ also works if used consistently when centering.

The comparison leaves out the shift $S/P$ and approximates $s/(12m)$ instead. For cap $K_0$ this gives $|t|\le\lfloor12m/(K_0+1)\rfloor$. It bounds the width of $T$ by
$$
K_0(S-\lceil N/P\rceil)+\left\lfloor12m/(K_0+1)\right\rfloor(P-S).
$$
Divide by $L$, round down and center as before. Both searches get the same stride and the same sharing of opposite signs.

## Why a match gives a factor

Take a unit $u$ modulo $N$, for example 2 on these odd inputs. Because
$$
a+tN-C=Li+(p-1)(tq-a),
$$
the powers $u^{a+tN-C}$ and $u^{Li}$ agree modulo $p$. Store the key $y+y^{-1}$ for each power $y$. Opposite indices have the same key. All rows use one list of $H$ keys for $u^{Lk}$ with $0\le k<H$. Begin with 2 and $v=u^L+u^{-L}$, then obtain each new key by multiplying the previous one by $v$ and subtracting the one before it.

For each row, multiply differences from its key modulo $N$ and take a gcd. A proper gcd splits the product. If the gcd equals $N$, test the individual differences. An exact equality modulo $N$ requires checking $T=C\pm Lk$ and the two possible roots
$$
\frac{T\pm\sqrt{T^2-4atN}}{2a}.
$$
Require an exact square, exact division and a proper divisor of $N$. Lean's `folded_recovery` proves that a true match gives $p$ by gcd or includes it in those checks. This covers a base of small order too, although many accidental matches can make refinement expensive.

For $15,998,179,931$ with $m=7$, two rows gave $a=t=7$, $C=1,778,700$ and $k=35$. Neither the row gcds nor the individual gcds gave a proper factor. The plus sign gives $T=1,819,860$. The quadratic check recovered $100,003\times159,977$.

## The 2,048-bit calculation

Take $P=2^{1024}$, $N\ge2^{2047}$, $m=1705\cdot293\#/6$ where $293\#$ is the product of primes through 293, $K=21\cdot2^{203}$ and $H=11\cdot2^{402}$. Use $S\ge\lfloor707P/1000\rfloor$. The [scale proof](../PrimeFactors/TiltedTraceScale.lean) checks the width inequality, the totient count and both size comparisons
$$
\varphi(m)+H<2^{407},\qquad 2^{811}<\varphi(m)H<2^{812}.
$$
For the comparison take $K_0=8\cdot2^{203}$. Since $S/P>0.706$, the first span is at most $S(P-S)/P\le0.208P$. Use its rounded-up bound and the same public lower bound on $S$ for the second span. Lean checks that the resulting shared table has more than $4H$ entries. This compares two sufficient budgets at a fixed modulus. It gives no optimality claim.

Generating the rows by a simple sweep costs $m-1$ gcd tests, modular inversions for the unit rows, continued fractions and arithmetic on the product. Each row then needs a powered key. The direct scan makes $\varphi(m)$ row gcds, up to $\varphi(m)H$ additional gcds and at most four candidate roots per exact equality. No large tables were built. Faster methods of matching lists would need their own cost and collision analysis.

Run `python3 -m experiments.tilted_trace_band` after `lake build`. The driver generates a Lean certificate for the 168 equal-width controls. The 255 products have a separate existing cohort certificate. The small benchmark uses independent Fermat discovery to certify the worked example.

This work builds on [Harvey's collision method](https://arxiv.org/abs/2010.05450), [Harvey and Hittmeir's congruence search](https://arxiv.org/abs/2105.11105), and the project's [weighted search](the-minimum-weighted-search.md), [quadratic rows](../PrimeFactors/QuadraticCollisionRows.lean) and [reciprocal keys](../PrimeFactors/TraceFoldedRight.lean). The finite comparison concerns the explicit constructions above. It does not improve the known general complexity exponent.
