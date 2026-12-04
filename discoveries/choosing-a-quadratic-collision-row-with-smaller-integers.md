# Choosing a quadratic collision row with smaller integers

One step in deterministic factoring searches chooses a short polynomial for each possible remainder of a prime factor. We proved that, in an explicit parameter range, the best bounded coefficient for one part of that choice can be selected using a much smaller modulus. This applies to every admissible product, including balanced products with dense, unstructured factors. The search must still consider many remainders and find an actual collision.

The starting point is the quadratic lattice in Gao, Feng, Hu and Pan's Algorithm 4.3. Their published balanced-case analysis retains the $N^{1/5}$ factor in the running time, with an improvement in logarithmic factors. Harvey's earlier algorithm gives the local modular power identity underlying this family of searches. The project proofs below are independently written algebraic reductions. [Gao, Feng, Hu and Pan](https://arxiv.org/html/2512.19076v1#S4) · [Harvey](https://arxiv.org/abs/2010.05450)

## What information does a quadratic row carry?

Let $N=pq$. Choose a modulus $m$ coprime to $N$ and a unit remainder $j$ modulo $m$. In the class $p=j+mx$, a public quadratic $g(x)=ax^2+bx+c$ carries the integer weight $t$ when
$$
m^2c-mjb+aj^2=tN.
$$
Such a row exists precisely when $aj^2\equiv tN\pmod m$. Put $B=mb-2aj$. At a true factor the integer label $i=g(x)/p$ obeys
$$
m^2i=ap+tq+B.
$$
The giant exponent is $E=a+tN+B$ and $E-m^2i=(p-1)(tq-a)$. For a unit base the two corresponding modular powers agree modulo $p$. Their difference can reveal $p$ by a gcd with $N$ when they differ modulo $q$.

All rows sharing $(a,t)$ differ by an integer multiple of $j+mx$. Adding that multiple shifts the label and the giant exponent together. It adds no new factor relation. At $221=13\cdot17$, the row $2x^2+7x+30$ for $m=5,j=3$ gives label four. The powers with exponents 688 and 100 differ by 104 modulo 221, whose gcd with 221 is 13. [Lean row classification and collision](../PrimeFactors/QuadraticCollisionRows.lean)

## How short a row can one public approximation supply?

Write $w=mc-jb=(Nt-aj^2)/m$ and choose a public bound $1\le a\le K$. A rational approximation gives $(K+1)|w|\le N$. Given $(a,w)$, Bézout's identity lifts it to a quadratic row, and one integer rounding centers the component parallel to the trivial row. For $D=j^2+m^2X^2$ and squared row length $H=c^2+b^2X^2+a^2X^4$, the resulting row satisfies
$$
4D(K+1)^2H\le4X^2N^2+(K+1)^2(4DK^2X^4+D^2).
$$
Here $X$ bounds the unknown index $x$ on the factor interval. The bound is an existence guarantee for a nontrivial row. The shortest residual in $w$ and the shortest entire three-coordinate row are different optimization problems. [Lean projected bound](../PrimeFactors/ProjectedCollisionRowBound.lean)

Set $s=j^2N^{-1}\bmod m$. Approximating $s/m$ gives a signed remainder $t\equiv as\pmod m$. Under $K(K+1)j^2\le N$, a suitable choice achieves the same norm bound as approximating with denominator $N$. The proof handles either sign when the usual approximation bound is an equality. A separate additive bound applies outside this range. [Lean small-modulus lift](../PrimeFactors/SmallModulusCollisionRows.lean)

## When does the smaller calculation give the exact optimum?

The residual to minimize is $|Nt-aj^2|$. If $2Kj^2<N$, a difference of one in $|t|$ dominates the perturbation from both possible coefficients. If $2K<m$, each absolute remainder has at most one admissible row, since the slope is a unit and two opposite signed lifts would have positive coefficient sum less than $m$. Thus an optimizer for $|t|$ is the unique optimizer for the full residual. If only $K<m$ holds, a minimum level has at most two rows and one final comparison can be needed. For $N=221,m=7,K=4,j=1$, the projected errors $-1$ and $+1$ tie, while the full residuals are 224 and 217. [Lean ordering, ties and counterexample](../PrimeFactors/ProjectedResidualOrdering.lean)

Two consecutive continued fractions give a short checkable witness. The first denominator $a$ fits the budget, the next $b$ exceeds it, the two signed errors $t,u$ have opposite signs or one is zero, and $|au-bt|=m$. Every admissible pair is an integer combination of those two rows. Any pair with positive denominator at most $K$ has absolute error at least $|t|$. An exact zero error certifies itself. [Lean minimum certificate](../PrimeFactors/BoundedSlopeMinimum.lean)

## Reproduced comparisons

- At $N=16{,}000{,}580{,}003$, $m=101$ and $K=10$, the small and full calculations selected identical coefficients in all 100 unit classes. Exhaustive enumeration confirmed each optimum. The 100 lanes share 50 small slopes, reducing the actual Euclidean divisions from 390 to 195. At $j=13$, base two with giant exponent $-80{,}002{,}898{,}018$ and baby index ten yields factor 100,003. Its companion is 160,001. The known primes enter after the lane comparison to identify the matching baby index.
- On the same product at $m=105$, its 48 unit lanes share six slopes. This reduces 168 Euclidean divisions to 21. The individual collision exponents still depend on the lane. [Earlier square-class counting proof](../PrimeFactors/AffineSlopeClasses.lean)
- For a deliberately synthetic 2,048-bit input, the comparison sampled 32 unit classes with a 410-bit modulus and a 205-bit coefficient cap. Both paths executed 1,329 Euclidean divisions, including the leading zero quotient and the first out-of-budget denominator. A kernel-checked certificate proves that each selected row uniquely minimizes the full residual over every permitted coefficient and signed lift in its lane. This sample measures row selection in 32 of the modulus’s unit classes. [Reproducible comparison and certificate generator](../experiments/projected_collision_rows.py)

Timing the approximation alone on precomputed fractions took 0.511 ms for all 32 small fractions and 1.186 ms for the full fractions on one arm64 machine with CPython 3.9.6. These are medians of nine interleaved batches of 50 sweeps. Modular inverses, row construction, modular powers and collision scans are outside that measurement. Even a single modulus on the scale $N^{1/5}$ can have roughly 410 bits at this input size. A faster calculation within each class leaves the cost of visiting the classes unresolved.
