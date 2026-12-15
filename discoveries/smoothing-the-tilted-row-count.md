# A finite smoothing argument for the tilted sieve

The [count of rows where several local tests fail](counting-exceptional-tilted-rows.md) used an external character-sum estimate. An elementary averaging argument removes that assumption and lowers the table budget. Using the same primes, 16 slices and the same prefix multiplier of 4, the guaranteed record count after merging falls by **5.05%**. The resulting bound is still above $2^{404}$ records. No tables of this size were built.

| Upper bound, shown as a base-two logarithm | Sharp intervals | Smoothed intervals |
|---|---:|---:|
| Merged rows with at least eight failed tests | 389.968261 | 388.968330 |
| Scheduled records, with merging | 404.116872 | 404.042050 |
| Scheduled records, without merging | 405.043117 | 404.835674 |

The logarithms are rounded for display. The [comparison](../experiments/tilted_smoothing.py) uses integers, the same $m=307\#/6$, primes 19 through 307, and [the same scheduling algorithm](../experiments/tilted_trace_schedule.py) on both sides. The averaging is used only to count the rows. It does not require the search to evaluate the character sums, and it does not change the setup or factor-recovery rules.

## Cover the original interval with overlapping boxes

The [Riemann proof notes](../docs/research.md#the-november-2026-release) discuss smoothing a prime sum. That suggested revisiting our finite character counts. Here it works on a finite cyclic group and uses neither zeros of an L-function nor a hypothesis about primes in progressions.

Fix a positive integer $R$ and an interval of $U$ consecutive indices. Let $J=\max(1,\lceil U/R\rceil)$ and $A=U+J-1$. Replace a sum over $0\le i<U$ by the average over

$$
i=x+y-(J-1),\qquad 0\le x<A,\quad 0\le y<J,
$$

dividing by $J$. Every original index occurs once for each $y$. The extra positions form two triangular edges. For a nonnegative summand this can only increase the sum. The mass is now $A\le(1+1/R)U$, and $A\le(R+1)J$. Apply this in both coordinates to the nonnegative product of local root counts **before** expanding it into signed terms.

## Why the signed terms cost less

Each nonempty subset of retained primes gives an odd squarefree modulus $f>1$. Write $\chi_f$ for the Jacobi symbol modulo $f$. At a single odd prime $p$ its shifted correlation is

$$
\sum_{y\bmod p}\chi_p(y+a)\chi_p(y+b)=p[a=b]-1.
$$

On the diagonal there are $p-1$ nonzero squares of signs. Off the diagonal the ratio $(y+a)/(y+b)$ runs over all residues except 1 as $y$ avoids $-b$, and the omitted denominator contributes zero. Expanding the square of a weighted sum gives $p\sum g(x)^2-(\sum g(x))^2$. Apply the resulting inequality one prime coordinate at a time using the Chinese remainder theorem. The [squarefree energy proof](../PrimeFactors/JacobiEnergy.lean) gives

$$
\sum_{y\bmod f}\left(\sum_{x\bmod f}g(x)\chi_f(y+x)\right)^2
 \le f\sum_{x\bmod f}g(x)^2.
$$

Complete periods cancel. Since 12 is a unit modulo $f$, the residual parts of each progression have distinct residues. Apply the energy bound to the indicator of one residual box and Cauchy–Schwarz to the other. The [box proof](../PrimeFactors/SmoothedJacobi.lean) covers arbitrary lengths, even beyond one period. For any signed start $a$ the squared magnitude of the averaged sum is at most

$$
\frac1{J^2}\left|\sum_{x<A}\sum_{y<J}\chi_f(a+12(x+y-(J-1)))\right|^2
\le f A/J\le (R+1)f .
$$

Multiplying the two one-dimensional bounds gives $(R+1)f$ for every nonprincipal term. For a set $s$ of retained primes, the total over a rectangle of original lengths $U,V$ is at most

$$
(1+1/R)^2UV+(R+1)\prod_{p\in s}(1+p).
$$

[Lean checks the covering inequality, the signed two-box estimate, the full character expansion and the ceiling inequalities](../PrimeFactors/TiltedSmoothing.lean). The rectangle theorem has no analytic hypothesis and no bit limit. Squarefreeness matters here. Repeated primes in a search modulus must still be charged as lifts outside the character.

## Effect on the finite forecast

Use $R=12$. In the [four-term count](counting-exceptional-tilted-rows.md), enlarge the area and endpoint terms $Q$ and $K/(dc_1)$ by $(13/12)^2$, rounding the multipliers outward. This leaves the actual coefficient cap $K$ unchanged. For $b$ slices the character constant becomes $C_0=12b\cdot13$, replacing $12b\cdot66^2$. All other factors stay fixed.

Varying $b$ and $R$ alone cannot take **this budget formula** below $2^{404}$. To see why, discard all the positive terms except the second Euler product. Its multiplier is at least $4(C_0Q_{\rm enlarged}^6)^{1/7}$. Put $a=K^2/12$ and $c=2mK/(K+1)$. With rounding removed in the favorable direction,

$$
C_0Q_{\rm enlarged}^6\ge12\frac{(R+1)^{13}}{R^{12}}\;b(a/b+c)^6.
$$

The minima over positive reals occur at $R=12$ and $b=5a/c$, by differentiation. The script rounds the resulting multiplier and all local coefficients down, applies the same cap at the number of unit rows and minimizes over the same schedules. Each tail enters with a nonnegative coefficient, so every admissible schedule costs at least the minimum obtained with these reduced tails. Its base-two logarithm is about $404.040081$. For comparison, $R=12$ and $b=24$ give about $404.040748$. The floor applies to the specific calculation with prefix multiplier 4. A sharper inequality can change it.

The common forecast, the passage from one rectangle to the full budget and this last parameter comparison are mathematical deductions and integer computations outside Lean. As a separate small control, the product-only search at $3{,}237{,}553{,}400{,}189$ recovered 1,750,009 and 1,850,021 using 88 shared entries, 24 giant records and 2,112 pair gcds. The smoothing calculation has no effect on this replay. Reproduce the comparison, control and 864 independent box checks with

~~~sh
python3 -m experiments.tilted_smoothing
~~~
