# Rounding seven pairs of quadratic readings with a theta series

For the two quadratic characters attached to a 2,048-bit product, a Gaussian series gives enough precision to round all fourteen initial readings to their exact integers. At each conductor $d=4N$ or $8N$, it suffices to retain the positive odd indices through approximately $55\sqrt d$. The seven orders reuse the same character at each index. **At conductor $8N$ alone, this schedule still visits more than $2^{1029}$ odd positions.** The seven pairs, once acquired, determine the two 32-bit readings at every later even order. [Tail, index counts and rounding](../PrimeFactors/SmoothedEvenMomentTail.lean) · [Seven-pair recurrence](../PrimeFactors/QuadraticMomentGridRecurrence.lean)

## The error budget

Let $N=pq\equiv1\pmod8$ for distinct odd primes. For $d=4N,8N$, let $\chi$ be the primitive odd quadratic character of discriminant $-d$. Its root number is $+1$. At $r=0,\ldots,6$, the symmetric approximate functional equation has the form

\[
 L(-2r,\chi)=\frac{(-1)^r(2r)!\,d^r}{4^r r!\,\pi^r\sqrt d}
 \sum_{n\text{ positive odd}} n\chi(n)\int_1^\infty e^{-\pi n^2t/d}
 \big(t^r+t^{-r-1/2}\big)\,dt.
\]

The formula follows by splitting the completed odd-character theta integral at one and using the functional equation on the lower half. The Lean result assumes this analytic equality and that the value being rounded is an integer. It proves absolute convergence of each displayed integral and bounds the omitted series. The project’s finite Bernoulli definition gives independent exact values for the controls below. [Johansson, equation (2), with symmetric splitting](https://arxiv.org/pdf/2110.10583#page=1) · [Finite Bernoulli interpretation](which-bits-repeat-across-even-orders.md)

Write $x=\pi n^2/d$. For $t\ge1$, the inequality $t^r\le e^{r(t-1)}$ bounds both powers in the integral. If $x\ge2r$ and $x>0$, integration gives an upper bound of $4e^{-x}/x$. With $K$ positive odd indices retained and $X+1\le2K$, the earlier order-zero tail estimate then bounds the absolute error at order $-2r$ by

\[
4\,(12)!\,d^r\;\frac{\sqrt d\,d}{2\pi^2 X^2}\,e^{-\pi X^2/d},
\qquad \pi X^2/d\ge2r.
\]

Set $X=55\sqrt d$ and $K=\lfloor(55(\lfloor\sqrt d\rfloor+1)+2)/2\rfloor$. For $1\le d\le2^{2051}$ the bound is below $1/4$. Independently, an absolute error of at most $2^{-1035}$ **per fully normalized term**, with at most $1/16$ further error in the accumulated sum, gives a unique nearest integer. Those absolute term widths include the factor outside the integral, the sign, the powers and the uncertainty in $\pi$, the exponential and the square root. The result does not prescribe a uniform floating-point working precision. [Truncation and rounding theorems](../PrimeFactors/SmoothedEvenMomentTail.lean) · [Underlying odd-index Gaussian bound](../PrimeFactors/SmoothedClassNumberTail.lean)

The constant 55 uses the stated bit-width cap. For fixed $r$ and growing $d$, the displayed bound gives a sufficient cutoff of order $\sqrt{d\log d}$ for absolute error below $1/4$. Character evaluation, high-precision special functions and accumulation are additional work at the retained positions. For each conductor the direct finite Bernoulli sum visits $d/2$ odd positions before zero characters are skipped. At order zero alone the repository also has a shorter cutoff for rounding a combined class-number reading. [Earlier order-zero estimate](rounding-a-smoothed-class-number-reading.md) · [Prior approximate-functional-equation algorithms and precision costs](https://arxiv.org/abs/2110.10583)

## Independent bounded checks

The replay used 100-decimal outward-rounded intervals and smaller cutoffs justified by the same general tail inequality. At each retained position it used an exponential and one positive series for $\int_0^1e^{-xu^2}\,du$. Integration-by-parts recurrences supplied all seven remaining kernel pairs. A separate full-period computation summed integer power moments and contracted them with exact rational Bernoulli numbers. Each of the 42 intervals contained just one integer and that integer matched the independent reading. [Interval replay](../experiments/smoothed_even_moment_intervals.py) · [Exact readings, widths and position counts](../benchmarks/smoothed-even-moment-intervals.json)

| Product | Odd positions at $4N$ | Odd positions at $8N$ | Largest interval width across both conductors |
| ---: | ---: | ---: | ---: |
| $33=3\cdot11$ | 36 | 51 | $<10^{-30}$ |
| $65=5\cdot13$ | 51 | 69 | $<10^{-24}$ |
| $161=7\cdot23$ | 78 | 108 | $<10^{-22}$ |

For instance, at $d=132$ the readings at orders $0,-2,-12$ were $4$, $-3212$ and $12948003580122487578825508$. Across all six conductors, three local CPython runs gave a median of 0.513 CPU seconds for the interval replay including its Bernoulli check, and 0.00253 seconds for the Bernoulli check alone. These timings cover the three small products in the table. The full-width result is a mathematical index bound. [Reproduce the checks](../experiments/smoothed_even_moment_intervals.py)
