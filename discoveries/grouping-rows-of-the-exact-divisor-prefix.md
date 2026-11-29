# Computing the same divisor prefix in fewer steps

For a product of distinct primes, the difference between two adjacent divisor sums is the sum of the primes. The expensive part is calculating those two sums. We can now compute each exact sum in $O(D^{1/3}\\log^2 D)$ large-integer arithmetic operations at cutoff $D$, by replacing groups of rows with exact formulas. This improves the square-root row count of the previous evaluator. The cube root of a 2,048-bit number is itself about 683 bits. The resulting calculation remains far beyond practical reach. [Exact prefix and row weights](../PrimeFactors/GroupedDivisorPrefix.lean) · [Earlier reconstruction from two readings](reading-modular-divisor-prefixes.md)

## What each row contributes

Let $P(D)$ add $\\sigma(n)-n-1$ over $2\\le n\\le D$. In a row with first coordinate $x$ between 2 and $H=\\lfloor\\sqrt D\\rfloor$, put $y=\\lfloor D/x\\rfloor$. The pair $(x,x)$ contributes $x$ once. Each partner from $x+1$ through $y$ contributes the sum of its two coordinates. Twice the resulting weight is
$$2xy+y^2+y-3x^2+x.$$
The optimized direct reference evaluates one quotient and one product $y(y+2x+1)$ per row. The other terms over all rows sum to $2-H^2(H+1)$ when $H\\ge1$. For a modular result the reference can accumulate modulo twice the modulus and halve once at the end. [Equality to the divisor prefix](../PrimeFactors/GroupedDivisorPrefix.lean) · [Scalar and grouped reference implementations](../experiments/grouped_reciprocal_prefix.py)

## Why the grouped calculation is exact

Set $T=\\lceil D^{1/3}\\rceil$. Above $T$, split the rows into shells beginning at $2^jT$. Each shell has at most $T$ blocks, each with width $L=2^j$. At a block starting at $A$, choose a rational approximation $p/q$ to $D/A^2$ with $1\\le q\\le L$ and $|p-qD/A^2|\\le1/L$. No prime factors enter this choice. For $0\\le t<L$, exact subtraction gives
$$g(A+t)-g(A)=(p-qD/A^2)t+\\frac{qDt^2}{A^2(A+t)},\\qquad g(x)=px+qD/x.$$
The first term has absolute value at most one. The second is between zero and one because $DL^3\\le A^3$. Thus $\\lfloor g(x)\\rfloor$ lies on four consecutive integer levels. For each of the three thresholds between them, completing the square gives a single interval of integer rows below it. At most six positions change the label, giving at most seven runs in a block. Strict inequalities matter when a root lies exactly on an integer row. [Schedule, levels and boundary count](../PrimeFactors/ReciprocalPrefixBlocks.lean) · [Slope existence and exact integer endpoints](../PrimeFactors/ReciprocalSlopeApproximation.lean)

On a run with label $K$, the exact quotient is $y=\\lfloor(K-px)/q\\rfloor$. Three sums suffice for the folded weight, namely the sums of $y$, $jy$ and $y^2$ over consecutive indices $j$. Euclidean division reduces all three together. Every two exchanges at least halve the positive denominator, so a denominator with at most $b$ bits takes at most $2b+1$ recursive calls. This bound holds for signed slopes and intercepts. [Executable moment evaluator and depth proof](../PrimeFactors/ReciprocalFloorMoments.lean) · [Run mass equals the sum of its original rows](../PrimeFactors/GroupedDivisorPrefix.lean)

A separate checker certifies a whole constant run with at most two integer square roots, one for each bounding level. A checked 171-row run had folded mass 2,409,883,377,765 and took three Euclidean calls. Checking just the endpoint labels would accept an invalid five-row example whose middle label drops by one. [Certificate, positive example and negative control](../PrimeFactors/GroupedPrefixCertificate.lean)

A complete check also verifies that the records start at row 2, join without gaps or overlaps, and end exactly at the public square root. Short records carry a direct-row budget. At $D=5{,}963$ the checker sums 61 rows directly and the last 15 in two runs, certifying $P(D)=11{,}455{,}107$. [Complete trace theorem and rejected malformed traces](../PrimeFactors/GroupedPrefixTrace.lean)

There are $O(T\\log D)$ blocks. Continued fractions select a slope in $O(\\log D)$ divisions, and each run takes $O(\\log D)$ operations on integers with $O(\\log D)$ bits. The number of integer square roots per block is bounded by a constant. The arithmetic count treats a division or an integer square root as one operation. Charging bit complexity adds polylogarithmic factors. Lean proves the schedule, its coverage and uniqueness, the four levels, six possible transitions, exact moment evaluation and its recursion bound. The asymptotic operation count combines these facts with the standard Euclidean algorithm bounds. For a 2,048-bit cutoff Lean gives at most $342\\cdot2^{683}$ scheduled blocks. The initial scalar part alone has cube-root size. [Full-size bound](../PrimeFactors/ReciprocalPrefixBlocks.lean)

## What changed on actual inputs

The holdout product was 678,499,402,121. Its prime factors were selected by a documented hash rule before running this comparison. The two evaluators received the cutoffs and modulus 32,767. They independently returned 14,011 and 30,311. Those readings and the public factor-width interval recover the sum 1,654,650 and the factors 750,077 and 904,573. [Input selection, exact prefixes and costs](../benchmarks/grouped-reciprocal-prefix.json)

| Work on the two holdout cutoffs | Result |
| --- | ---: |
| Scalar folded rows | 1,647,418 |
| Grouped accumulator updates | 600,081 |
| Grouped variable divisions or quotient/remainder pairs | 1,130,840 |
| Grouped integer square roots | 17,591 |
| Grouped divisions by small fixed constants | 999,822 |
| Balanced trial remainders to find a factor | 51,505 |

An optimized scalar loop was faster at every timed cutoff. At a 52-bit cutoff, grouping used 4,850,574 updates compared with 47,453,131 direct rows. The median CPU times for the same modular output were 6.36 seconds grouped and 3.84 seconds scalar. These are three-run measurements on one arm64 machine with CPython 3.9.6. Timing is optional and machine-dependent. The registered fixture checks deterministic counts. Reproduce the comparison with `python3 -m experiments.grouped_reciprocal_prefix --timings`. [Replay and baseline](../experiments/grouped_reciprocal_prefix.py) · [Tests on signed moments, endpoints and prefixes](../tests/test_grouped_reciprocal_prefix.py)

## Mathematical context

D. H. J. Polymath used dyadic intervals and rational approximation to compute **unweighted** sums of floor quotients in cube-root time up to subpolynomial factors. Sladkey gave a different decomposition for that problem. Here the two coordinate weights and the diagonal correction lead to the three exact moments above. Alcántara, Blanco, Criado and Santos also gave an elementary algorithm to enumerate the lower integer hull of a hyperbola in $O(D^{1/3}\\log^2 D)$ arithmetic operations. This prior work places the exponent in context. [Polymath, Section 2.1](https://arxiv.org/pdf/1009.3956) · [Sladkey](https://arxiv.org/abs/1206.3369) · [Integer-hull enumeration, Corollary 1.4](https://arxiv.org/html/2501.19193v1#S1)

On an edge of the lower integer hull for $xy\ge D+1$, rounding its rational height upward and subtracting one gives $\lfloor D/x\rfloor$ at each integer row. One Euclidean moment evaluation then supplies the weighted edge mass. At $D=54$, three quotients 10, 9 and 7 give doubled mass 250. For the lower cutoff $D=N-1$, every divisor pair of $N$ is already an exposed vertex of this hull, so a complete vertex list can also be scanned for the product directly. [Hull-to-weighted-prefix theorem and worked edges](../PrimeFactors/DivisorPrefixHullEdge.lean)

Li's 2026 preprint reports an expected $D^{9/28+o(1)}$ algorithm for the unweighted divisor count. Its smoothing correction uses factorizations of nearby integers. Applying that estimate to an exact weighted prefix or its adjacent difference would require a separate argument. All the grouped arithmetic here is unconditional. [Li, Sections 1–3](https://arxiv.org/html/2609.29949v1)
