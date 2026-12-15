# How to divide a Fermat search between two ends

Suppose we can test 252 guesses for the midpoint of two primes. How many should we spend at the high end of its possible range? On a synthetic 2,048-bit example there are 253 ways to divide the work. **We only have to compare four.** In this case the best choice is to spend everything at the low end.

This saves work when choosing a plan. The 252 tests still have to be made, and we need two more roots to report the exact endpoints of the remaining interval. On this example they all missed. The number of integers left still has 1,022 bits.

## Why one period is enough

Write $N=pq$ with odd primes $p<q$ and $Q(x)=x+\sqrt{x^2-N}$. At the correct midpoint $H=(p+q)/2$, $Q(H)=q$. For any $y\ge x\ge\sqrt N$ and $t\ge0$, the [Lean proof](../PrimeFactors/FermatAllocation.lean) gives

$$
Q(y+t)-Q(x+t)\le Q(y)-Q(x).
$$

The same shift at both ends leaves a narrower or equal interval of possible larger factors. This follows by squaring inequalities between nonnegative quantities.

List the admissible midpoints as $h_0,\ldots,h_L$. For $3\nmid N$ the [sieve using 16 and 9](how-far-six-square-tests-can-move-the-factor-cutoff.md) gives $h_{i+d}=h_i+72$, where $d$ is four or six. More generally the proof allows any positive number of positions per period. If $k\le L$ tests miss, with $t$ taken from the high end and $k-t$ from the low end, the remaining larger factor must lie in

$$
[Q(h_{k-t}),\ Q(h_{L-t})].
$$

Replacing $t$ by its remainder modulo $d$ shifts both endpoints in **midpoint space** by the same nonnegative multiple of the period. Thus no allocation gives a narrower real interval than the best among $0,\ldots,\min(k,d-1)$. Rounding to integers may change the result by one. In fact, for any single residue class modulo any positive integer, a real-width winner leaves at most one more member of that class than any other allocation. This compares the enclosures after the stated misses. It makes no prediction about which schedule finds a factor first.

## Choosing a split without probing the endpoints

Computing exact roots for every plan would already test many of the positions under consideration. The [experiment](../experiments/fermat_allocation.py) instead uses one fixed table of 256 small integer square roots. For each endpoint it computes $D=x^2-N$, discards an even number $2s$ of low bits until the index fits in a byte, and reads $a=\lfloor\sqrt{\lfloor D/2^{2s}\rfloor}\rfloor$. The root lies between $2^sa$ and $2^s(a+1)$.

When these width bounds overlap, we compare the movement at the two ends using

$$
Q(y)-Q(x)=y-x+\frac{y^2-x^2}{\sqrt{y^2-N}+\sqrt{x^2-N}}.
$$

Replacing the denominators with the root bounds gives rational comparisons. If neither check can certify a winner the planner reports that it is undecided. The proof covers the inequalities given valid bounds. The table implementation and measurements are checked by independent enumeration in the experiment.

## A case where a split helps the enclosure

For $N=39512653$ the first four offsets from $\lfloor\sqrt N\rfloor$ are 2, 10, 20 and 28. Five trials allow six allocations. The four necessary comparisons use eight extra discriminant calculations and eight table lookups. The upper bound on the width for $t=1$ is 674, below the other three lower bounds of 776, 904 and 902.

| Trials from the high end | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Larger-factor integers left | 790 | 613 | 993 | 1,039 | 1,156 | 1,101 |
| Odd integers left | 395 | 307 | 496 | 519 | 578 | 551 |

The selected enclosure is 7,321 through 7,933, containing 7,451. Both the selected and the ascending five-trial runs use one product root, one division for the width cap, the small sieve setup, five trial roots and two endpoint roots. **Seven ascending trials would have found $5303\cdot7451$ directly.** A shorter enclosure need not lead to an earlier hit.

## Checks beyond the example

* We tested every pair of distinct 12-bit primes whose product has 24 bits and leaves at least six possible midpoints. For 1,747 of the 10,385 products, five misses would leave a single midpoint. Every plan then has width zero. We skip the planner and probe that endpoint just once. The byte bounds settled 86 more products immediately. With 40,464 additional rational comparisons, 8,792 products in all had a certified choice. The period rule and single-midpoint shortcut together removed 17,008 of the 62,310 hypothetical plans from comparison. We checked the count guarantee on all integers, odd integers and integers equal to 3 modulo 7.
* On the [synthetic 2,048-bit control](../benchmarks/sparse-product-positions.json), eight byte lookups and three rational comparisons certified the all-ascending plan. Separately, computing all 253 exact enclosures confirmed it minimized the integer count.

Run `python3 -m experiments.fermat_allocation` for the planner, searches and independent comparisons. The exhaustive comparisons are validation work outside the planner's cost.
