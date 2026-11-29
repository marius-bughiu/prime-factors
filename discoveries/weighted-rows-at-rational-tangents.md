# Counting rows around several rational tangents

A single public threshold works around the square root of the cutoff. A rational slope moves the same calculation to another part of the divisor table. For any integers $p,q>0$, define
$$H=\\left\\lfloor\\sqrt{qD/p}\\right\\rfloor,\\qquad E=qD-pH^2.$$
At coordinate $x=H-j$, the integer label of the reciprocal curve is
$$px+\\lfloor qD/x\\rfloor=2pH+\\left\\lfloor\\frac{E+pj^2}{H-j}\\right\\rfloor.$$
The last term increases with $j$. If $b=\\lfloor E/H\\rfloor$ and $pj^2+(b+2)j<H$, it is either $b$ or $b+1$. A single quadratic threshold locates the change. On each side an affine floor and three Euclidean moments supply the exact weighted sum. [Rational center, crossing and mass](../PrimeFactors/ReciprocalTangentWindows.lean)

For **every** $2^{2047}\\le D\\le33\\cdot2^{2042}$, take the slopes $5/4$, $6/4$ and $7/4$. Each interval contains $2^{510}$ successive coordinates in the actual table. The intervals are disjoint, and both $x$ and $\\lfloor D/x\\rfloor$ have 1,024 bits throughout. Exactly $3\\cdot2^{510}$ distinct rows are covered. These are possible coordinates before divisibility and primality testing. The width restriction on $D$ is part of the theorem. [Location and disjoint counts](../PrimeFactors/ReciprocalTangentWindows.lean)

There is also an upper bound on this style of coverage. Allow all slopes $1\\le p/q\\le2$ with $q\\le Q$, even unreduced duplicates. If the actual correction can rise by at most $k$ on the left side, then $pj^2<(k+1)H$. The union of all possible integer coordinates therefore has size at most
$$2Q\\bigl(\\lfloor\\sqrt{(k+1)\\lfloor\\sqrt{D}\\rfloor Q}\\rfloor+Q\\bigr).$$
For a 2,048-bit cutoff, $Q=2^{128}$ and $k=2$, even that enlarged union has fewer than $2^{706}$ coordinates. This counts one-sided windows with the specified variation bound. [Actual-level envelope and menu bound](../PrimeFactors/ReciprocalTangentWindows.lean)

## One moment calculation per scheduled block

The general cube-root schedule has up to four possible integer levels in a block. Suppose the row moves from level $c-1$ to $c$. The quotient changes only when $px\\equiv c\\pmod q$. On those rows, the increment to the doubled folded weight is exactly $2(x+(c-px)/q)$. For a single threshold, the rows at or above that level are the complement of one interval. Intersecting the two outside pieces with the congruence gives at most two arithmetic progressions, each with a closed linear sum. An incompatible shared gcd gives zero. [Threshold increments and progression total](../PrimeFactors/ReciprocalThresholdCorrection.lean)

Thus a whole scheduled block requires one Euclidean moment calculation at its lowest possible level and up to six progression totals. The earlier evaluator restarted the moment calculation at every run. At $D=1{,}200$ a worked four-level block has doubled mass 19,290. A second slope with a shared factor shows one threshold vanishing exactly. Computing the slopes, inverses, endpoints and correction totals all incur arithmetic costs. [Correctness, four-level bridge and worked examples](../PrimeFactors/ReciprocalThresholdCorrection.lean) · [Original evaluator and fair scalar comparison](grouping-rows-of-the-exact-divisor-prefix.md)

On scheduled blocks, consecutive continued fractions provide an inverse already as part of the slope calculation. If $a/b$ precedes $p/q$, their determinant $pb-qa$ equals $+1$ or $-1$, so $(pb-qa)b$ inverts $p$ modulo $q$. On the 40-bit holdout, checking 11,629 determinants removed 41,597 extended-Euclidean steps. Across the two modular prefixes the variable divisions and quotient/remainder calls fell from 1,130,840 with the run evaluator to 1,073,082. The new method summed 30,324 qualifying coordinates via 8,289 nonempty progressions. [Determinants, exact outputs and charged operations](../benchmarks/reciprocal-threshold-corrections.json)

On the 52-bit cutoff the median exact-prefix CPU time fell from 6.12 seconds for the earlier run evaluator to 5.13 seconds. The optimized scalar loop took 3.52 seconds in the same three-repetition comparison. The modular times were respectively 6.29, 5.34 and 3.77 seconds. Timing is optional and varies by machine. Reproduce these two comparisons with `python3 -m experiments.reciprocal_threshold_corrections --timings exact` and `--timings modular`. [Timing harness and independent checks](../experiments/reciprocal_threshold_corrections.py)
