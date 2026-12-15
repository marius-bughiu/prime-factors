# Four families of tilted weights

We can tell which combinations of weights are impossible before doing any search. The key is to group them by whether the first weight is divisible by 2, by 3, by both or by neither. For [the search with 60 auxiliary primes](skip-half-the-starting-rows-again.md), counting these four families separately lowers the combined table bound from $2^{402.921971}$ to $2^{402.902181}$, a **1.36%** reduction. The search uses the same guesses, slope rule, weights and stride. It needs no extra information about either factor. The tables remain far too large to build.

## A case where both 2 and 3 matter

Given only $N=2,605,808,485,100,167$ and the promise that both primes are below $2^{26}$, the small search with modulus 385 reaches weights $a=96$ and $t=108$. Here $a$ is divisible by both 2 and 3. Divide both weights by six. The expression $16+18N$ has to leave remainder 2 or 10 modulo 12. It leaves 10. The other ten remainders can be left out of the count for this family.

The successful row gives

$$
96(50,500,001)+108(51,600,167)
=9,727,125,132+24\cdot385^2\cdot195 .
$$

The run started with 120 guesses, kept 108 distinct rows, generated lists of 291 and 116 entries and used 462 order checks and 33,756 pairwise gcds. The benchmark separately certifies the factorization. The new estimate changes no step in this run.

## One quotient identifies the family

Let $N$ be the product of two distinct 1,024-bit primes with $N\ge 2^{2047}$. Let $m$ be the product of the primes from 5 through 311 except 17 and 41. Both $N$ and $m$ are coprime to 6. The [primitive direction](which-weights-can-the-search-return.md) satisfies $t=sa+12mz$, where $12\mid 1+sN$ and $\gcd(a,z)=1$. In a term of the [divisor expansion](counting-exceptional-tilted-rows.md), write $a=dc_1x,\ t=dc_2y$, with $x>0$ and signed $y$. Here $d=\gcd(a,m)>0$, and $c_1,c_2$ are coprime positive divisors of $d$. All of $d,c_1,c_2,m,N$ are units modulo 12. Put $A=c_1$, $B=c_2N$, and $g=\gcd(x,6)=\gcd(a,6)$. We use only one copy of each prime in $g$, even when higher powers divide $x$. The integer $w=(Ax+By)/12$ satisfies

$$
dw=a\frac{1+sN}{12}+mNz .
$$

Every prime dividing $g$ divides $a$ and is coprime to $mNz$. Hence $w$ is a unit modulo $g$. Also $g\mid y$ since $B$ is a unit there. Set $x=gu,\ y=gv$. For each possible $u\bmod12$ and unit $k=w\bmod g$ there is exactly one class of $v\bmod12$ satisfying

$$
Au+Bv\equiv (12/g)k\pmod{12}.
$$

In the small example $d=c_1=c_2=1$ and $g=6$. The quotient $w=(96+108N)/12$ leaves remainder 5 modulo 6. The class $k=5$ gives the target $2\cdot5=10$ above.

| $g$ | Eligible positive $x\bmod 6$ | Number of $u$ classes | Number of $k$ classes | Rectangles per slice | Area relative to the original 12-class bound |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 1 | 1, 5 | 4 | 1 | 4 | $1/3$ |
| 2 | 2, 4 | 8 | 1 | 8 | $1/6$ |
| 3 | 3 | 6 | 2 | 12 | $1/9$ |
| 6 | 0 | 12 | 2 | 24 | $1/18$ |

[Lean checks the quotient, the labels, coverage for positive first weights and signed second weights and the prefix counts](../PrimeFactors/TiltedRadix.lean). Dividing by $g$ changes the character argument by a square, a unit at every remaining prime. Each rectangle still uses two step-12 progressions.

## Charging the four families

In a slice of vertical width $Y_i=Rs_i/(63b)$, each eligible $x$ admits at most $\varphi(g)(Y_i/(12gdc_2)+1)$ possible integers $y$. The four densities $\rho_g$ of eligible $x$ are $1/3,1/3,1/6,1/6$. At cut $k$, include the first $n=\lfloor kK/(bdc_1)\rfloor$ positive integers. Among them there are at most $\rho_g n+e_g$ eligible integers with $e_g=4/6,4/6,3/6,0$ respectively. This follows by checking six remainders. By [summation by parts](hexagonal-tilted-weights.md#charging-the-sloping-edges), each excess costs the widest slice only. Since $\rho_g\varphi(g)=1/3$, the four area bounds before smoothing are $Q_g/(d^2c_1c_2)$ with

$$
Q_g=\left\lceil\frac{KR\sum_{i=0}^{b-1}s_i}{36g\cdot63b^2}\right\rceil,\qquad K=24R.
$$

The unit-label multiplicities summed through $n$ equal $n+\lfloor n/3\rfloor$. For the other coordinate the four excesses cost

$$
\sum_g \frac{e_g\varphi(g)}{12g}
=\frac{4}{6\cdot12}+\frac{4}{6\cdot24}+\frac{3\cdot2}{6\cdot36}=\frac19 .
$$

The combined endpoint allowance is therefore $4K/(3dc_1)+Y_0/(9dc_2)$. Charge every endpoint for all possible omitted roots, $2^{\omega(m/d)}$. We may then exchange $c_1,c_2$ in the second term because this preserves the failed primes and their assignment weights.

Choose the [character prefix](counting-exceptional-tilted-rows.md#choosing-the-prefix-separately-for-each-term) separately for each family and each assignment. This is a choice within the counting proof. It makes no additional passes over the search rows. With smoothing denominator $h$, take

$$
Q'_g=\left\lceil Q_g(h+1)^2/h^2\right\rceil,\quad C_g=4gb(h+1),\quad
W=\left\lceil(4K/3+Y_0/9)(h+1)^2/h^2\right\rceil.
$$

Use the same four local polynomials, with their multipliers replaced by

$$
16\sum_g Q'_g,\qquad
\sum_g\left\lceil\frac{129}{64}\big(C_g(Q'_g)^6\big)^{1/7}\right\rceil,\qquad
\sum_g\left\lceil\sqrt{C_gR_0Q'_g}\right\rceil,\qquad W,
$$

where $R_0=\prod_{\ell\mid m,\ \ell<128}(1+\ell)$. In the second term the six largest local factors $1+\ell$ are capped at 128 as in the earlier bound. Sum the four families before applying the orientation correction, then take the minimum with earlier bounds at each failure threshold.

## What changed at 2,048 bits

With $b=26$ slices and smoothing denominator $h=12$, the new count improves the bounds for rows with at least $j$ failed tests for $4\le j\le11$. We keep the earlier bounds everywhere else. The two list budgets are about $2^{401.625}$ and $2^{402.135}$. The rounded total includes the same 2,248,560 complete periods as before.

Lean checks the family restrictions, the prefix and area inequalities, the shared table counts and the arithmetic for the ten rounded groups. Deriving those group inputs from the character bounds still uses the argument above and [an integer calculation](../experiments/tilted_radix.py). [Tests](../tests/test_tilted_radix.py) cover signed weights and the rounding. Reproduce the calculation and the small search with

~~~sh
python3 -m experiments.tilted_radix
~~~
