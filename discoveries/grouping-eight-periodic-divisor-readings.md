# Computing the weighted divisor reading in longer blocks

For $44{,}969=193\times233$, the weighted divisor prefixes at $44{,}968$ and $44{,}969$ are both **373,010**. Their zero difference matters. After removing the known weight of the product, the code identifies both primes as 1 modulo 8. For $47{,}897=211\times227$, the prefixes are **399,938** and **399,940**. Those two extra units identify both primes as 3 modulo 8. The new evaluator takes the cutoff as its only mathematical input. It computes the same integer prefix in $O(D^{1/3}\log^2(2+D))$ arithmetic operations for fixed period eight, improving the exponent of the earlier square-root row calculation. The reading recovers prime remainders. [Prefix decoder](one-weighted-reading-for-the-prime-classes.md) · [Checked block and prefix equalities](../PrimeFactors/GroupedPeriodicDivisorReading.lean) · [Exact controls](../benchmarks/grouped-periodic-divisor-reading.json)

## The six floor sums

Give divisors in residues 3, 5 and 7 modulo eight the weights 1, 2 and 4. All other weights are zero. Let $P(D)$ be the sum of the weights of all positive divisors of all integers through $D$. With $h=\lfloor\sqrt D\rfloor$, $y=\lfloor D/x\rfloor$ and $A(t)$ the total weight of the integers from 1 to $t$, the short-row formula gives

$$P(D)=\sum_{x=1}^{h}\big(w(x)y+A(y)\big)-hA(h).$$

The last term removes the square counted in both orientations. For each of the three nonzero residues $r$, the first term selects rows where $x\equiv r\pmod8$, and the second counts the positive integers at most $y$ in that residue. [Short-row proof](../PrimeFactors/WeightedDivisorResidueCode.lean)

A run is a consecutive interval $x=L+i$, $0\le i<n$, where the shear label $K=px+\lfloor qD/x\rfloor$ stays constant, with $q>0$. On that interval $y=\lfloor(K-px)/q\rfloor$. Two scalar floor sums give the entire contribution of a residue $r$. Put $o=(r-L)\bmod8$ and $s=(8-r)\bmod8$. They are

$$\sum_{0\le j<\lfloor(n+7-o)/8\rfloor}
\left\lfloor\frac{K-p(L+o+8j)}q\right\rfloor,
\qquad
\sum_{0\le i<n}
\left\lfloor\frac{K-p(L+i)+s q}{8q}\right\rfloor.$$

The second identity uses $\lfloor(\lfloor v/q\rfloor+s)/8\rfloor=\lfloor(v+s q)/(8q)\rfloor$. Each floor sum has an ordinary Euclidean recurrence whose depth is logarithmic in the denominator. Lean uses the first component of the verified floor-moment recurrence. Python computes just that scalar total. Multiply the two totals for each residue by its weight, then add all six. The same two-total identity applies to every basis residue, including positive multiples of eight. A general fixed weight table can be assembled by linearity. [Per-residue identity and six-call bound](../PrimeFactors/GroupedPeriodicDivisorReading.lean) · [Euclidean recurrence](../PrimeFactors/ReciprocalFloorMoments.lean)

At $D=2^{40}-17$, the 32 rows from 330,304 through 330,335 have $p=131,q=13,K=86{,}544{,}053$. Their combined weighted contribution is **186,402,583**, before the global square correction. Lean independently checks the run certificate and the row sum. The replay also checks both component totals for every one of the eight residues on these same coordinates. [Lean worked run](../PrimeFactors/GroupedPeriodicDivisorReading.lean) · [Component totals](../benchmarks/grouped-periodic-divisor-reading.json)

## Cost of acquiring the reading

Set $T=\lceil D^{1/3}\rceil$. The first $O(T)$ rows can be visited individually. In the remaining range up to $h$, a shell of width-$W$ blocks starts at $WT$, for powers of two $W$. There are at most $T$ blocks in each of $O(\log D)$ shells. A convergent to $D/L^2$ at the left endpoint supplies a slope with $1\le q\le W$ and $|p-qD/L^2|\le1/W$. Its integer certificate fits a few multiplications and a comparison. Within the block the label has at most four consecutive values and six possible change positions. Quadratic inequalities locate those changes with a bounded number of integer square roots. At most seven runs per block require at most 42 scalar floor sums. A fixed cutoff for directly visiting short blocks changes the initial constant. [Block schedule and boundary bound](../PrimeFactors/ReciprocalPrefixBlocks.lean) · [Slope and strict sublevel inequalities](../PrimeFactors/ReciprocalSlopeApproximation.lean)

Each slope search, integer square root and floor recurrence costs $O(\log(2+D))$ arithmetic operations on $O(\log(2+D))$-bit integers. This yields the stated arithmetic bound, with a further polylogarithmic cost for bit operations. The proof checker accepts a list of supplied run records and validates contiguous coverage. Storing the list costs space proportional to its length. The Python evaluator streams one block at a time. The Python implementation independently generates these intervals from the public cutoff. It verifies the slope error and computes the endpoints directly. The asymptotic estimate combines the block count, change bound and Euclidean depth. Sladkey previously gave a cube-root algorithm for the unweighted divisor summatory function. The period-eight calculation uses the repository’s own implementation. [Trace checker](../PrimeFactors/GroupedPeriodicDivisorReading.lean) · [Python schedule and floor sums](../experiments/grouped_periodic_divisor_reading.py) · [Sladkey’s unweighted count](https://arxiv.org/abs/1206.3369)

At a 2,048-bit cutoff, $T>2^{682}$. Independently reading the prefixes through $N-1$ and $N$ still schedules work on that scale. Each gives one residue modulo seven for the decoder. The estimate lowers the arithmetic exponent for acquiring this clue. The direct prefix below the first grouped block already exceeds a practical 2,048-bit computation. [Full-width schedule bound](../PrimeFactors/ReciprocalPrefixBlocks.lean) · [Scope of the factor-ending code](../PrimeFactors/WeightedDivisorResidueCode.lean)

## Checks against direct counting

An independent sieve added each divisor’s weight to its multiples through 2,048. All **2,049** cutoffs, including zero, agreed with both the direct hyperbola evaluation and the grouped evaluation. The grouped path traversed 12,308 runs across these cutoffs with a scalar-width limit of one. Six adjacent-product controls include all four equal-ending cases and two unequal-ending cases. The larger fixed receipt checks the entire prefix $78{,}718{,}629{,}262$ at $2^{32}-17$. Replay these checks with `python3 -m experiments.grouped_periodic_divisor_reading --check`. [Receipt](../benchmarks/grouped-periodic-divisor-reading.json) · [Replay](../experiments/grouped_periodic_divisor_reading.py)

For timing, the scalar reference handles eight consecutive rows at once. It visits each quotient only once and drops complete weight periods, whose mass is zero modulo seven. The grouped evaluator uses the same scalar routine for its short blocks. Both include setup, all arithmetic and the final overlap correction. The table gives process CPU seconds in Python 3.9.6 on arm64, using the median of three alternating-order evaluations for each method. Every cutoff is $2^b-17$. Timing data are kept outside the deterministic receipt. [Timing and counter definitions](../experiments/grouped_periodic_divisor_reading.py)

| Cutoff bits | Scalar-width limit | Direct row divisions | Grouped variable divisions or divmods | Direct seconds | Grouped seconds |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 40 | 32 | 1,048,575 | 1,216,217 | 0.107 | 0.173 |
| 48 | 32 | 16,777,215 | 16,659,409 | 1.595 | 2.521 |
| 52 | 32 | 67,108,863 | 53,638,768 | 5.838 | 8.149 |
| 52 | 64 | 67,108,863 | 50,190,807 | 5.557 | 6.596 |
| 54 | 128 | 134,217,727 | 99,828,102 | 11.414 | 11.106 |

At 52 bits, increasing the limit to 64 removed about 25% of the variable divisions relative to direct counting. The grouped implementation still took about 19% longer in that comparison. The counts also charge the Euclidean slope setup and changes of run. Each Euclidean state contributes two divmods and one variable division. Integer square roots and fixed-denominator operations consume additional time. Use `--timings --bits 40 48 52 --scalar-width 32 --repeats 3` to repeat the first three rows.

After examining the smaller cutoffs, we selected width 128 for a fresh 54-bit input. The grouped method used about 26% fewer variable divisions and its median CPU time was 2.7% lower. The three grouped samples ranged from 11.082 to 11.494 seconds, and the direct samples from 11.400 to 11.416 seconds. Direct counting won one of the three comparisons. These measurements support a small median gain at that cutoff and configuration. Repeat it with `--timings --bits 54 --scalar-width 128 --repeats 3`.
