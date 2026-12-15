# Two signed Euler readings per scale

**128 fixed measurements would determine two unknown 1,024-bit primes from their product.** Each measurement can have absolute error up to $2^{-19}$ after normalization. The largest height is $2^{1009}$. The missing step is an efficient way to evaluate those measurements. On 39,407, even preparing the direct calculation encounters both factors.

The [earlier single-frequency method](reading-a-factor-gap-at-one-public-frequency.md) needed absolute error below $2^{-1033}$ at a low frequency. The [two-batch cosine method](factor-recovery-from-boundary-readings.md) took up to 2,050 measurements at coarser precision. This result trades precision against the number and heights of the measurements. The signed observations use a different character from the cosine method. A smaller count alone gives no running-time comparison.

## What to measure

Let $N=pq$ with distinct odd primes within a factor of two. Use a primitive real Dirichlet character $\chi$ with $\chi(N)=-1$. Call the prime with positive sign $p$ and the one with negative sign $q$, in either size order. The [character selection argument](reading-a-factor-gap-at-one-public-frequency.md#choosing-the-character) explains where a Dirichlet GRH estimate can help bound the search for that character. The decoding proof assumes the character and uses no zero-location hypothesis.

Let $\eta$ be the character induced from level $m$ to $mN$. At any positive height $t$, use $c=t\log N/2$ and form the real observation

$$
Y(t)=\sin c-\tfrac12\operatorname{Im}\left(e^{ic}\frac{L(it,\eta)}{L(it,\chi)}\right).
$$

The quotient is $(1-p^{-it})(1+q^{-it})$. After rotation the two middle terms have opposite phases. Thus $Y(t)=\sin(tx)$ for the signed quantity $x=(\log q-\log p)/2$. The [Lean proof](../PrimeFactors/SignedEulerSamples.lean) connects this identity to the two L-functions, including nonvanishing of the denominator. The error budget covers the whole normalized observation, including the public rotation.

## Why two heights work

Choose integers $B\ge2$ and $K\ge1$ with $q\le B^K$. Request all pairs $t=B^i,2B^i$ for $0\le i<K$ in advance. Each reading must be within $1/(8B)$ of its true value.

Start with $x$ in $[-\pi/6,\pi/6]$. At stage $i$, multiply the current interval by $B^i$. It has length at most $\pi/3$. For two possible scaled phases $a\le b$, put $z=(a+b)/2$. At least one of $|\cos z|$ and $|\cos(2z)|$ is at least $1/2$, since $\cos(2z)=2\cos^2 z-1$. The sine subtraction formula and the lower bound $\sin y\ge2y/\pi$ on $[0,\pi/2]$ now give

$$
\max\big(|\sin b-\sin a|,\ |\sin(2b)-\sin(2a)|\big)\ \ge\ (b-a)/\pi .
$$

Two candidates fitting the same readings differ by at most $1/(4B)$ in each observed coordinate. Their scaled distance is therefore at most $\pi/(4B)$, which suffices for the next stage. This also handles a sine turning point where one reading alone is insensitive to the difference.

In practice intersect the current interval with both inverse-sine conditions and retain the smallest interval containing the result. Each scaled interval stays short, so this procedure never enumerates a full period of possible turns. Lean proves the pairwise contraction and exact recovery using the lower endpoint of the set fitting all measurements. The numerical driver uses the enclosing intervals and checks their widths separately.

After $K$ stages the uncertainty in $x$ is at most $\pi/(3B^K)$. If $a$ is the lower endpoint, then $X=\sqrt N\exp(a)$ lies below $q$ by at most $\pi/3$. An approximation $A$ to $X$ within $1/4$ suffices for the exact odd-integer rounding formula

$$
q=2\left\lfloor(A+1/2)/2\right\rfloor+1,\qquad p=N/q .
$$

| Radix $B$ | Stages $K$ | Readings at most | Normalized error at most | Maximum height |
| --- | ---: | ---: | ---: | ---: |
| $2^4$ | 256 | 512 | $2^{-7}$ | $2^{1021}$ |
| $2^{16}$ | 64 | 128 | $2^{-19}$ | $2^{1009}$ |
| $2^{64}$ | 16 | 32 | $2^{-67}$ | $2^{961}$ |

The heights are still enormous. Even forming the public phases to bounded error requires enough precision for the large multipliers.

## What the public calculation costs

The [reproduction script](../experiments/signed_euler_samples.py) uses the character modulo four for two small products congruent to three modulo four. With $B=16$, $K=2$, the heights are 1, 2, 16 and 32. The script constructs the induced character from the product, evaluates eight L-values by Euler–Maclaurin summation, and rounds each normalized measurement to a multiple of $1/128$. It uses the expected factors only after decoding.

| Product | Readings multiplied by 128 | Final interval for the negative-sign prime | Factors | Gcd tests | Hurwitz sums | Fermat midpoints |
| ---: | --- | --- | --- | ---: | ---: | ---: |
| 8,611 | −21, −40, −69, 116 | [78.9688, 79.0504] | 109 × 79 | 34,443 | 67,400 | 2 |
| 39,407 | 30, 58, −74, 120 | [250.9187, 251.1132] | 157 × 251 | 157,627 | 312,008 | 6 |

Each Hurwitz sum uses 16 initial terms and six Bernoulli corrections. The observed normalized errors were below 0.004 in both examples. These are floating-point checks. Lean verifies the implication from error-bounded observations and the separate factor certificate for 39,407. The evaluator's errors have no formal enclosure.

Run `python3 -m experiments.signed_euler_samples` to reproduce the experiment. The direct induced-character mask tests all $4N-1$ positive indices below the level, so a nontrivial gcd already gives away a factor. The measurements would need a different evaluation method to help the original search.
