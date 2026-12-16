# Counting weight pairs with repeating patterns

The [four-family count](four-families-of-tilted-weights.md) splits a region of possible weights into many smaller rectangles. Bounding every rectangle separately makes the estimate too high. We can keep larger rectangles and count only the allowed points inside them. A short repeating pattern tells us which points to keep.

This lowers the combined table bound by **3.58%**, from about $2^{402.902181}$ to $2^{402.849562}$ entries. The search itself is unchanged. For two distinct 1,024-bit primes whose product has 2,048 bits, the resulting bound is still far beyond practical use. The argument builds on [finite smoothing](smoothing-the-tilted-row-count.md), an idea suggested by the [Riemann project notes](../docs/research.md#the-november-2026-release). It uses no hypothesis about zeros of an L-function.

## A pattern in a successful search

Given $N=2,605,803,132,100,061$ and a bound of $2^{26}$ on both primes, the search using modulus 385 found weights 57 and 87. The first is divisible by 3 and odd. The quotient $(57+87N)/6$ must therefore be even and indivisible by 3. Of every six consecutive integers only the ones with remainders 2 and 4 can work. Here the remainder is 4.

The search recovered both primes at index 158,

$$
57(50,500,001)+87(51,600,061)
=6,805,636,164+24\cdot385^2\cdot158 .
$$

This example was selected to illustrate the odd multiple of 3 case. The search started from the product and size bound, visited 120 starting guesses, kept 106 distinct rows and generated 291 shared entries and 124 giant entries. It performed 462 order checks and 36,084 direct pairwise gcds. The ordinary benchmark separately certifies the factorization.

## Which points to count

Keep the notation $a=dc_1x,\ t=dc_2y$, $A=c_1,\ B=c_2N$ and $g=\gcd(x,6)$ from the four-family argument. The integer $w=(Ax+By)/12$ is coprime to $g$. Work with the original $x,y$ throughout. For each eligible $x$ class modulo the step $s$, there is just one class of $y$ making $z=(Ax+By)/s$ integral because $B$ is a unit modulo 12. On this rectangle of progressions, $z=z_0+Ai+Bj$ for the two step indices $i,j$.

| $g$ | Step $s$ | $x$ classes | Keep when | Mean $\delta$ | Error per rectangle $\lambda$ |
|---:|---:|---:|:---|---:|---:|
| 1 | 6 | 2 | $z$ even | $1/2$ | $1$ |
| 2 | 6 | 2 | $z\equiv2\bmod4$ | $1/4$ | $1$ |
| 3 | 6 | 1 | $z\equiv2,4\bmod6$ | $1/3$ | $3/2$ |
| 6 | 12 | 2 | $z\equiv1,5\bmod6$ | $1/3$ | $3/2$ |

For the first two rows, the zero-one indicator is respectively $(1+(-1)^z)/2$ and $(1+(-1)^z-2\cos(\pi z/2))/4$. For the last row put $\zeta=e^{2\pi i/6}$. Its indicator is

$$
\frac{2-2(-1)^z-(\zeta^{2z}+\zeta^{-2z})+(\zeta^z+\zeta^{-z})}{6}.
$$

Replace $z$ by $z+3$ for the third row. [Lean checks the step-six reductions](../PrimeFactors/TiltedHybridMask.lean) and [the six-term expansion](../PrimeFactors/TiltedSixthMask.lean), including signed starts. Since $A,B$ are units modulo 12, each exponential splits into a constant phase and one wave of the same order on each coordinate.

## Why the error stays small

For a rectangle of lengths $U,V$, multiply the nonnegative product of local root counts by its zero-one indicator **before** smoothing. In the first coordinate use $J=\max(1,\lceil U/h\rceil)$ and $L=U+J-1$, averaging over indices $i=r+t-(J-1)$ with $0\le r<L,\ 0\le t<J$. Thus $L\le(h+1)J$. Apply the same construction to the other coordinate. Every original point has full weight. The extra points have nonnegative weight.

Expand the product of root counts as in the [character argument](counting-exceptional-tilted-rows.md). A nonempty subset of retained primes gives a Jacobi character of squarefree conductor $f>1$ coprime to 6. The constant wave has the [usual bound](smoothing-the-tilted-row-count.md#why-the-signed-terms-cost-less). For another wave, group the indices of each interval by their argument modulo $f$ and sum their complex weights in each residue. Let $M(n)$ be the sum of squared absolute values of these totals for a length-$n$ interval. The squared absolute value of the corresponding averaged character sum is at most

$$
f\,M(L) M(J) / J^2 .
$$

Indeed, expand the product of the two folded weights. Its real and imaginary parts are the two coordinates of the convolution against the real Jacobi character. [The bilinear inequality](../PrimeFactors/TiltedPhaseEnergy.lean) applies the squarefree energy bound to each coordinate and Cauchy–Schwarz to their product. [The folded-box proof](../PrimeFactors/TiltedPhaseBoxes.lean) uses integer pairs to avoid numerical complex arithmetic.

Repeated visits to one residue are $f$ indices apart. Because $f$ is a unit modulo 12, their phases traverse a cycle in either direction. For orders 2, 3 and 4 the squared magnitude of a sum of $n$ consecutive phases is at most $n$. For primitive sixth roots the squared magnitudes are $0,1,3,4,3,1$ as $n$ runs through residues modulo 6. This gives three bounds,

$$
M(n)\le 3n/2,\qquad M(n)\le 4f,\qquad M(n)=n\quad(n\le f).
$$

For $J\le f$, use $M(J)=J$ and $M(L)\le3L/2$. For $J>f$, use $M(L)\le4f$ and $M(J)\le3J/2$. In either case $M(L)M(J)\le(3/2)(h+1)J^2$ for $h\ge3$. The [fourth-root](../PrimeFactors/TiltedFourPhase.lean) and [sixth-root](../PrimeFactors/TiltedSixPhase.lean) proofs cover arbitrary lengths. The latter scales both coordinates by two, so its squared norms are four times the values above.

Multiplying the two one-coordinate estimates costs at most $(h+1)f$ for ordinary waves, or $3(h+1)f/2$ for primitive sixth roots. For the empty subset the constant wave gives the mean times the enlarged area. Every other wave satisfies the same bound with $f=1$ by the same interval calculation with just one residue and character 1. Adding absolute coefficients gives $(2+2+2+2\cdot3/2)/6=3/2$ in the last two rows. Thus each rectangle costs at most

$$
\delta(1+1/h)^2UV+\lambda(h+1)\prod_{\ell\ \mathrm{retained}}(1+\ell).
$$

## From rectangles to table entries

For fixed $x$, the mean contribution in a slice of vertical width $Y_i$ before smoothing is at most $\delta(Y_i/(sdc_2)+1)$. In each row $\delta/s=\varphi(g)/(12g)$ and $\delta\le\varphi(g)$. Hence the [earlier area and endpoint allowances](four-families-of-tilted-weights.md#charging-the-four-families) remain valid. Multiply the last column of the table by the number of classes. The four character constants $C_g$ now use $(2,2,3/2,3)b(h+1)$, rounded up, in place of $(4,8,12,24)b(h+1)$.

Use $b=30$ slices and $h=15$. Keep the lower of the new and previous upper bounds separately at each failure threshold. Thresholds 4 through 12 improve. The two list budgets are about $2^{401.365}$ and $2^{402.212}$ entries. This still pays for 2,248,560 complete periods, with the same setup, order checks and recovery costs as the [60-prime search](skip-half-the-starting-rows-again.md).

[Lean verifies the final rounded arithmetic and shared list counts](../PrimeFactors/TiltedPhases.lean). The passage from individual weighted sums through the rectangle expansion and failure counts to the ten rounded group inputs uses the written argument and [integer calculation](../experiments/tilted_phases.py). [Tests](../tests/test_tilted_phases.py) include 672 direct twisted sums, small masked rectangles, signed indices and the end-to-end example. Run the calculation with

~~~sh
python3 -m experiments.tilted_phases
~~~
