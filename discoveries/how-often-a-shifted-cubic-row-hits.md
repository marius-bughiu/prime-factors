# How often a shifted cubic row hits a zero

For a fixed product $N=pq$ of distinct primes above three, the complete trace-three cubic discriminant row has $2(p+q-2)$ Jacobi zeros. What would a short piece of the row reveal? Pick a starting coefficient uniformly modulo $N$ and inspect $H$ consecutive coefficients. **Testing $2H$ ordinary consecutive integers for a common divisor with $N$ has at least as much chance of seeing a nonunit.** For short windows the two probabilities agree exactly. With two 1,024-bit primes and $H=2^{40}$, even this chance is below $2^{-981}$. These probabilities concern random starting positions on each fixed product. [Full row count](what-a-fixed-cubic-discriminant-row-counts.md) · [Window comparison](../PrimeFactors/CubicDiscriminantWindowBaseline.lean)

## Counting what a window contains

The discriminant at inverse coefficient $s$ is $-(4s+15)(s-3)^2$. A Jacobi zero occurs when either $4s+15$ or $s-3$ shares a prime with $N$. A literal window has $H$ sites and two linear tests per site. One can combine each pair before computing a gcd, both in the cubic scan and in the ordinary comparison. A zero records presence of a nonunit and may include a gcd equal to $N$. [Trace-three identity](../PrimeFactors/CubicDiscriminantFiberThree.lean)

Write $C(t)$ for the number of zero sites in the window beginning at $t$. If $4(H-1)+27<\min(p,q)$ and $H\geq1$, the complete distribution over all $N$ shifts is

| $C(t)$ | Number of starting positions |
| --- | ---: |
| 0 | $(p-2H)(q-2H)$ |
| 1 | $N-(p-2H)(q-2H)-4H(H-1)$ |
| 2 | $4H(H-1)$ |

For each prime, the $2H$ possible indexed hits give distinct starting residues. The Chinese remainder theorem pairs any starting residue on the $p$ side with any on the $q$ side. Two marked sites require choosing a position for each prime, choosing different positions, and choosing one of two linear factors at each. This gives the last row. For larger $H$ some residues coincide. An ordinary consecutive scan of length $2H$ still uses exactly $\min(p,2H)$ different residues modulo $p$, and likewise at $q$. That is the most any fixed schedule of $2H$ tests can cover if each test singles out at most one start per prime. Its miss count is $\max(p-2H,0)\max(q-2H,0)$. [Paired-test count](../PrimeFactors/CubicDiscriminantWindowCounts.lean) · [Distribution of actual Jacobi zeros](../PrimeFactors/CubicDiscriminantWindow.lean)

For $N=2021=43\cdot47$, the difference between counting hits and detecting at least one is visible even at width four.

| Tests | No zero | One zero | Two zeros |
| --- | ---: | ---: | ---: |
| Four cubic sites | 1,365 | 608 | 48 |
| Eight ordinary integer sites | 1,365 | 600 | 56 |

At width five the cubic misses 1,258 times, compared with 1,221 misses in ten ordinary sites. The fourth and zeroth cubic positions now share one local branch modulo 43 because $4\cdot4\equiv-27\pmod{43}$. The control evaluates the integer cubic and the actual Jacobi symbol at every start. [Independent census](../tests/test_cubic_discriminant_window.py)

## How much the count fluctuates

The mean is $\mu=2H(p+q-2)/N$ at every width. In the short range of the table, the exact variance is

$$
V=\mu+\frac{8H(H-1)}{N}-\mu^2 .
$$

Predicting $C(t)$ by a constant $c$ gives mean squared error $V+(c-\mu)^2$. The least root mean squared error for a constant prediction is therefore $\sqrt V$. For $H>0$, rescaling one window as $NC(t)/H$ gives an unbiased estimate of the full zero count, with root mean squared error $(N/H)\sqrt V$. This is an evaluation of that particular estimator. The mean itself contains the unknown factor sum. [Exact rational mean and squared error](../PrimeFactors/CubicDiscriminantWindowVariance.lean)

At arbitrary width the two-site correlations give the answer. Put $M=(p-2)(q-2)/N$, the probability a single site misses. For each prime $v\in\{p,q\}$, let $u_v(d)$ be the number of different residues among $0,27,4d,4d+27$ modulo $v$. It equals two if $4d=0\bmod v$, three if $4d=\pm27\bmod v$, and four otherwise. The probability both sites miss is $(p-u_p(d))(q-u_q(d))/N$. The covariance of the zero marks at lag $d$ is consequently

$$
K(d)=\frac{(p-u_p(d))(q-u_q(d))}{N}-M^2 .
$$

Summing $K(|i-j|)$ over $0\le i,j<H$ gives the exact variance at every width, including windows that wrap around the whole product. The formulas use $p$ and $q$ to analyze the observations. Direct acquisition for an unknown product still inspects the chosen coefficients or linear gcd tests. [Arbitrary positions, centered covariance and all-width variance](../PrimeFactors/CubicDiscriminantWindowCovariance.lean)
