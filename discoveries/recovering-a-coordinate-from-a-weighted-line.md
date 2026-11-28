# Recovering a factor coordinate from a weighted line

For 119,423, the block from 301 through 314 has a possible factor pair on the line $5x+4y=3091$. The product and the label tell us $x$ has remainder 2 modulo 5 and remainder 3 modulo 4. Together these say $x=7\pmod{20}$. The only such integer in the block is **307**. Division gives 389, and both $307\cdot389=119423$ and $5\cdot307+4\cdot389=3091$ hold. The neighboring label 3092 requires $x=16\pmod{20}$, which skips this block entirely. The established quadratic solver takes one discriminant square root on the successful line. [Checked examples](../PrimeFactors/QuotientStripLineCoordinate.lean) · [How the product supplies the block and labels](covering-a-factor-interval-with-five-lines.md)

## What a line reveals

Suppose we know $N$, a block of possible divisors $x$, and coprime positive weights $u,v$. The chord enclosure supplies a short list of labels $z$. For each label, combining $z=ux+vy$ with $xy=N$ gives

$$
ux\equiv z\pmod v,\qquad zx\equiv vN\pmod u.
$$

Let $g=\gcd(z,u)$. For a genuine factor pair $g$ divides $y$, hence $N$. We can discard the label if $g\nmid N$. Otherwise put $h=u/g$. The two remainders are

$$
x\equiv a=v(N/g)(z/g)^{-1}\pmod h,\qquad
x\equiv b=zu^{-1}\pmod v.
$$

The inverses exist because $z/g$ is coprime to $h$ and $u$ is coprime to $v$. A modulus of 1 supplies the sole remainder 0. Take $0\le b<v$. The combined residue is $b+v[((a-b)v^{-1})\bmod h]$, with stride $hv$. One extended Euclidean calculation for the slope gives both $u^{-1}\pmod v$ and $v^{-1}\pmod u$. The latter also works modulo $h$. A second calculation with $z$ gives both $g$ and the inverse of $z/g$ at the reduced modulus. This reasoning applies to composite products and repeated factors. For example, $N=21$, weights $(6,5)$ and label 57 give $g=3$ and $x=7\pmod{10}$. The same label at $N=22$ fails the divisibility condition. [Gcd reduction, CRT formula and completeness](../PrimeFactors/QuotientStripLineCoordinate.lean)

A block of $W$ integer positions has at most $\lceil W/(hv)\rceil$ trial coordinates. This gives at most one when $hv\ge W$. When $g=1$ and $u\ge v$, $v^2\ge W$ suffices. At $u=v=1$ the stride is 1 and every position remains. The upper bound on the denominator in the chord construction allows both cases. The experiment tests the candidate by dividing $N$ by $x$ and checking the weighted sum. The Lean proof also checks an equivalent test that obtains $y$ from the line and multiplies $xy$. [Probe and exact verification theorems](../PrimeFactors/QuotientStripLineCoordinate.lean)

## Work through the first factor

Each entry gives **discriminant square roots / trial divisions** through actual first-factor termination. All three methods use the same ascending Farey blocks and the same exact modulo-24 filter. The hybrid uses CRT when the stride covers the block, rejects a label when its gcd is incompatible, and uses the original quadratic solver for shorter strides. The two small cohorts report totals. [Measurement and inputs](../benchmarks/quotient-strip-coordinate.json) · [Earlier Farey comparison](reusing-lines-between-factor-intervals.md)

| Inputs | Original quadratic | CRT on every eligible line | Hybrid | Hybrid Euclidean divisions |
| --- | ---: | ---: | ---: | ---: |
| 99 prescribed-ratio products | 776 / 99 | 0 / 1,391 | 273 / 207 | 3,028 |
| 64 holdout products | 210 / 64 | 0 / 502 | 93 / 91 | 578 |
| 41-bit product | 48 / 1 | 0 / 117 | 3 / 5 | 379 |
| 46-bit product | 1,189 / 1 | 0 / 1,605 | 68 / 77 | 10,535 |

In complete scans, the hybrid used **57 roots and 38 divisions** on the 41-bit product and **118 roots and 108 divisions** on the 46-bit product. The original used 584 and 1,720 roots respectively, plus one trial division on each product. On the larger input, 1,351 computed progressions missed their blocks completely. Gcd computation, modular reduction and CRT alignment still cost work on these misses. The benchmark uses gcd information only to decide the current line. [Complete counts](../benchmarks/quotient-strip-coordinate.json)

On macOS arm64 with CPython 3.9.6, the instrumented 46-bit first-hit scan took a median **13.74 ms** with the original solver, **18.07 ms** with CRT throughout, and **17.58 ms** with the hybrid. The Euclidean steps run in Python so they can be counted, while the original uses the built-in integer square root. These figures measure the implementations on this small control. Both methods still visit all the scheduled strips before the hit. The 2,048-bit unit-slope tail is a proven limitation for CRT coordinate recovery. [Unit-slope tail](how-many-square-tests-survive-a-factor-interval-sweep.md)

Replay with `python3 -B -m experiments.quotient_strip_coordinate`. Add `--timings` for five measured CPU-time repetitions after warm-up on each larger input. The independent small check covers 30,324 block and label combinations, compares the raw congruences with the computed progression, and enumerates the actual factor pairs to check all three solvers. All 165 cohort inputs also compare an explicit early stop with the first-hit snapshot of the complete scan. [Replay source](../experiments/quotient_strip_coordinate.py)
