# One square root per Lehman search interval

The upper end of a Lehman search interval can be tested with an integer inequality. On 96 small products this cut the number of square roots used to locate interval endpoints from **27,494 to 13,747** and replaced 13,747 upper-endpoint divisions with 96 setup divisions. Every input returned the same first factor-producing square. Across 32 timing runs of the entire 96-input batch, median CPU time on an arm64 Mac with Python 3.14.7 fell from 21.822 ms to 20.895 ms using ordinary discriminant roots. [Operation counts](../benchmarks/quotient-strip-integer-radius.json) · [Benchmark and timing command](../experiments/quotient_strip_integer_radius.py)

## Why two integer radii suffice

Let $r=\lfloor\sqrt[3]{N}\rfloor$, $s=r+1$, and $1\le k\le r$. We seek an integer $z$ with $z^2-4kN=d^2$. At a genuine square, the upper bound in Lehman’s interval is equivalent to

$$
16ks^2d^2\le N(16ks+1).
$$

The main part of this bound is $d^2\le N/s$. The possible extra allowance, $N/(16ks^2)$, admits at most one further integer value of $d$. Since $r^3\le N<(r+1)^3$, the integer part of $\sqrt{N/s}$ is $t=r$ if $sr^2\le N$ and $t=r-1$ otherwise. Both choices use only the cube root already calculated by the search. [Exact integer-radius theorem](../PrimeFactors/QuotientStripIntegerRadius.lean) · [Lehman’s original interval](https://doi.org/10.1090/S0025-5718-1974-0340163-2)

Set $G=s(t+1)^2-N$, a positive integer, and compute $K=\lfloor N/(16sG)\rfloor$ once. Substitution in the inequality shows that $d=t+1$ is allowed exactly for $k\le K$. The integer gap radius is consequently $t+1$ through that cutoff and $t$ afterward. Start at the first allowed congruence class at or above $\lceil\sqrt{4kN}\rceil$, and visit successive sums while $z^2-4kN$ stays at most the squared radius. Every genuine square in the original order survives, including endpoint equality. Each label excluded by rounding the radius has a nonsquare discriminant. [Window, congruence and subset proofs](../PrimeFactors/QuotientStripIntegerRadius.lean)

For $N=96,696,851$, we obtain $r=t=458$ and $K=2$. Multiplier 2 gives $z=27,817$ and $d=459$. The gcd of $z+d$ with $N$ is 7,069 and the other prime is 13,679. Using 458 as the radius for every multiplier would lose this first square. Multiplier 3 already uses the smaller radius. [Checked example](../PrimeFactors/QuotientStripIntegerRadius.lean)

## How often the extra unit is needed

Fix $r$ and $k$. Among all integers in $[r^3,(r+1)^3)$, the number assigned the larger radius at $k$ is exactly

$$
\left\lfloor\frac{sr^2}{16sk+1}\right\rfloor+
\left\lfloor\frac{s^3}{16sk+1}\right\rfloor .
$$

There are two terms because $t$ changes at $sr^2$. In each part, write $N=A-G$ for its upper endpoint $A$. The larger radius applies if and only if $(16sk+1)G\le A$, so its inputs occupy the last consecutive positions before that endpoint. Their combined fraction is strictly below $1/(24k)$. Summing over $k$ shows that, for an integer selected uniformly from this cube-root interval, the expected number of larger-radius multipliers through $r$ is less than $(1+1/2+\cdots+1/r)/24$. The sample space includes every integer in the interval. A frequency estimate restricted to balanced prime products would need additional information. [Finite count and average in Lean](../PrimeFactors/QuotientStripRadiusPopulation.lean)

## Search work and measurements

Both implementations visited 13,747 multipliers through the first splits on the 96 prespecified products, using the same prime-width promise. The new loop performed 18,919 sum-square comparisons, including the comparison that stops each exhausted interval. It admitted 5,268 aligned labels, down from 5,270. The main experimental gain came from removing upper-endpoint calculations. The two earlier 41- and 46-bit controls also retained the same first square. [Per-input and aggregate comparisons](../benchmarks/quotient-strip-integer-radius.json)

| Reader of the candidate gap | Endpoint roots, old → new | Discriminant roots, old → new | Median batch CPU, Python 3.9.6 | Median batch CPU, Python 3.14.7 |
|---|---:|---:|---:|---:|
| Ordinary integer root | 27,494 → 13,747 | 401 → 401 | 30.027 → 27.181 ms | 21.822 → 20.895 ms |
| Lifted residue and fallback | 27,494 → 13,747 | 58 → 58 | 32.021 → 29.389 ms | 22.832 → 21.965 ms |

The timings cover the complete instrumented search for all 96 products per repetition in a rotated order. A separate exhaustive check for every $8\le N\le8192$ covered 119,753 windows and preserved all 12,855 integral-square labels admitted by the reference, while dropping 3,201 nonsquares. Reproduce the counts with `python3 -m experiments.quotient_strip_integer_radius` and the timings with `--timings 32`. The full-size cost of finding a productive multiplier from the product remains open. [Exact reproducible checks](../experiments/quotient_strip_integer_radius.py) · [What the product and balance allow](what-balance-alone-leaves-possible.md)
