# When a small multiplier exposes a different factor relation

On $563{,}879=569\cdot991$, setting aside three units exposed the factors with **zero binary splits**. Setting aside one positive unit needed two splits, and a negative unit needed one. A search alternating $+3$ and $-3$ found the factors in seven integer square roots including setup. The comparison with 2,472 small products found cases where the extra multipliers helped and many more where the unit searches did better. [Lean proof and control](../PrimeFactors/BinarySplitMultiplier.lean) · [Measured search](../experiments/binary_split_multipliers.py)

Write $N=pq$ with distinct primes and fix a nonzero signed integer $c$. Choose nonnegative integer $r$ and positive integer $t$ with $r+t=N-c$. The square test takes $z=r+2c$ and asks if $z^2-4cN$ is an integer square. Inside the range $|z|<N+c$, a square forces a relation $z=ap+bq$ with integers $a,b$ satisfying $ab=c$. The two shifted roots share proper factors with $N$ when $c$ is coprime to $N$. A common factor of a smaller nonzero $c$ and $N$ can also be found by a direct gcd. The range excludes the case where a shifted root contains all of $N$. Since $t>0$, the remaining range condition is just $N+3c+r>0$, automatic for $N>3|c|$. [Factor allocation and exact range](../PrimeFactors/BinarySplitMultiplier.lean)

For $|c|=k$ prime, put $e=\operatorname{sign}(c)$. When $p<q<2p$, every successful trace also satisfies
$$N(k+2e)^2<2z^2<N(1+2ek)^2.$$
The endpoints use the product and chosen multiplier only. For odd $c$, $r$ must agree with $N-c$ modulo four; for $|c|=2$, the experiment uses parity. These restrictions help count and skip candidates in the two signed intervals.

## What counts as a split?

If $c$ has already been set aside, the minimum further cost to expose $r,t$ as binary groups in $N-c$ is $v_2\binom{N-c}{r}$. To make a positive $c$ from the original ordinary powers of $N$, add $v_2\binom Nc$. The three-group total is the sum of the three popcounts minus the popcount of $N$. A negative reserve uses a separately supplied negative term. On the example with $c=3$ the extra positive setup costs zero. [Three-group minimum theorem](../PrimeFactors/BinarySplitMultiplier.lean)

At $563{,}879$ the three actual parts are $3,\ 2{,}692,\ 561{,}184$. The signed-three search used four square roots to set the intervals, three candidate roots, 76 transitions in the counting table, 68 edges to locate candidates and one gcd. The same signed-three search without the split filter needed 25 total roots. Matched Fermat used 17 including endpoints. An unsieved signed-two search takes eight on this product. These are counts of operations with different costs. At $636{,}679=631\cdot1{,}009$, a separately reserved $-2$ exposed residual 257 and the two-sign search took six roots versus 18 without the split filter. [Complete operation counts](../experiments/binary_split_multipliers.py)

## How well did it work across all small products?

For all 2,472 eligible products with factor widths four through ten, each sign-pair menu received eight square roots, including its endpoint calculations. For this comparison each signed reserve was supplied and the remaining budget was zero splits.

| Alternating reserves | Products recovered | Products missed by the capped unit search but recovered here |
| --- | ---: | ---: |
| $+1,-1$ | 419 | — |
| $+2,-2$ | 53 | 47 |
| $+3,-3$ | 67 | 52 |

Without the eight-root cap, positive reserves $1,2,3$ have zero remaining split cost on 152, 187 and 183 products, respectively. Charging the full cost of making the positive reserve from the original word brings the counts to 152, 73 and 100. The general identities establish when these representations work. The results leave open a cheap general way to pick a successful multiplier and residual. [Census, schedules and setup costs](../experiments/binary_split_multipliers.py)
