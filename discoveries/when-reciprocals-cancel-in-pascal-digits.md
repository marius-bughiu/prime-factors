# When do reciprocals cancel in the first three Pascal digits?

For a product of two 1,024-bit primes, Lean rules out a factor from each of the first three base-$N$ digits of any signed Pascal-column difference through column **466**. The previous guarantee ended at 465. At the boundary, computing the sizes of the actual coefficients buys the extra column. Cancellation in their denominators helps at other columns but saves no denominator factor at 465, 466 or 467. [Lean theorem](../PrimeFactors/PascalReducedDenominator.lean) · [Previous bound](how-far-the-first-pascal-digits-can-reach.md)

## A denominator for every column pair

Let $H_k=\sum_{j=1}^k 1/j$ and $E_k=\sum_{1\le i<j\le k}1/(ij)$, with both sums zero at $k=0$. Expanding $\prod_{j=1}^k(1-X/j)$ gives coefficients $1,-H_k,E_k$ through degree two. These higher harmonic sums also occur in the theory of unsigned Stirling numbers of the first kind. Leonetti and Sanna study the valuations of the individual sums. Here the denominator must work simultaneously for both coefficients and every prefix. [Leonetti and Sanna, *On the p-adic valuation of Stirling numbers of the first kind*](https://arxiv.org/abs/1605.07424)

Write $\Delta(K)$ for the least common multiple of the reduced denominators of all $H_k,E_k$ for $0\le k\le K$. It clears every difference $H_v-H_u,E_v-E_u$. Conversely, the differences from prefix zero include every coefficient, so any universal denominator must be a multiple of $\Delta(K)$. Lean proves the least-denominator property at every horizon and proves $\Delta(K)\mid D_2(K)$, where $D_2(K)=L(K)L(\lfloor K/2\rfloor)$ and $L(k)=\operatorname{lcm}(1,\ldots,k)$, with $L(0)=1$. [Lean definitions and divisibility proofs](../PrimeFactors/PascalReducedDenominator.lean) · [Termwise denominator](the-exact-denominator-for-distinct-pascal-terms.md)

## Which prime powers cancel?

For each odd prime $\ell\le K$, let $a$ be the largest exponent with $\ell^a\le K$. The prime-power form of the denominator is

$$
\Delta(K)=D_2(K)\Big/
\prod_{\substack{\ell\ \mathrm{odd\ prime},\ a\ge2\\
                  \ell^a\le K<\ell^a+\ell^{a-1}}}\ell .
$$

For instance, 3 drops from the termwise denominator at $K=9$ and reappears at $K=12$. At $K=27$ the windows for 3 and 5 overlap, giving a ratio of 15. The initial values are $\Delta(0)=\Delta(1)=1$.

To see the formula, apply the common-denominator condition to successive increments. Their values are $1/j$ and $H_{j-1}/j$. Summing the increments recovers every prefix. For a prime $\ell$, the exponent in $D_2$ is the sum of the two largest $\ell$-adic exponents among the column numbers, counting distinct columns. Take $K\ge2$ and $\ell\le K$.

- When $2\ell^a\le K$, the increment at $j=2\ell^a$ has exactly one earlier term with denominator divisible by $\ell^a$, at $i=\ell^a$. Both columns have exponent $a$. The unique term of largest denominator exponent survives after summing and gives the full exponent $2a$.
- For $\ell=2$, put $j=2^a$. Among the earlier columns, exactly $2^{a-1}$ has exponent $a-1$. The increment therefore has reduced denominator exponent $2a-1$, which attains the termwise bound. Lean proves this for all $K\ge2$ using mathlib's exact valuation of $H_{2^a-1}$. [Mathlib's harmonic valuation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Harmonic/Int.html)
- For odd $\ell$ with $\ell^a\le K<2\ell^a$, put $b=\ell^{a-1}$. The termwise exponent is $2a-1$. If $K\ge(\ell+1)b$, choose $j=(\ell+1)b$. The unique earlier $\ell^a$ column achieves this exponent.
- In the remaining range $\ell^a\le K<(\ell+1)b$, a pair attaining $2a-1$ must involve $\ell^a$ and one of $b,2b,\ldots,(\ell-1)b$. All these pairs enter in the single increment at $j=\ell^a$. After scaling by $\ell^{2a-1}$ their sum reduces to $\sum_{t=1}^{\ell-1} t^{-1}=0$ modulo $\ell$, by pairing $t$ with $\ell-t$. Thus that increment loses at least one power, and all other second-order increments already have denominator exponent at most $2a-2$. At $j=2b$ the unique earlier multiple of $b$ attains $2a-2$ when $a\ge2$. For $a=1$, the first-order increment $1/\ell$ retains the full exponent one.

The odd-prime case split above is a paper proof. Lean verifies the reciprocal cancellation and restoration identities, the full binary case and the exact-denominator recurrence. An independent check uses $2E_k=H_k^2-\sum_{j\le k}j^{-2}$ to compute every cumulative denominator for $0\le K\le2048$ and compares it with the prime-power formula. [Lean lemmas](../PrimeFactors/PascalReducedDenominator.lean) · [Exact rational controls](../tests/test_pascal_reduced_denominator.py)

## What changes in the factor search?

For $N=pq$ with primes $K<p\le q$, take the signed Pascal entries $S_k=(-1)^k\binom{N-1}{k}$. The coefficients cleared by $D=\Delta(K)$ satisfy

$$
DS_k\equiv D-N(DH_k)+N^2(DE_k)\pmod{N^3}.
$$

The largest magnitude of either cleared coefficient difference through column $K$ is $D\max(H_K,E_K)$, attained by using the empty prefix and the full prefix. The previous carry argument adds at most $D$. Thus if $D(1+\max(H_K,E_K))<p$, every digit at position 0, 1 or 2 of $S_v-S_u$ is zero or coprime to $N$. Position $i$ means $\lfloor(S_v-S_u)/N^i\rfloor\bmod N$, including negative differences. [Congruence and carry proof](../PrimeFactors/PascalReducedDenominator.lean)

| Last column $K$ | Bits in $\Delta(K)=D_2(K)$ | Bits in exact coefficient height including carry | Bits in previous $(K+2)D_2(K)$ |
|---:|---:|---:|---:|
| 465 | 1008 | 1013 | 1017 |
| 466 | 1016 | 1021 | 1025 |
| 467 | 1025 | 1029 | 1034 |

Every 1,024-bit prime is at least $2^{1023}$. At column 467 the denominator alone exceeds this uniform threshold, leaving the digit outcome there open. These exclusions save tests on early columns. They supply neither a successful later column nor a practical method for finding unknown 1,024-bit factors. [Kernel-checked boundary](../PrimeFactors/PascalReducedDenominator.lean)

For a small control chosen to exhibit cancellation, take $N=1{,}827{,}043{,}607=42{,}667\cdot42{,}821$. At $K=9$, $D_2=30{,}240$ and $\Delta=10{,}080$. The exact height falls from 127,965 to 42,655, twelve below the smaller prime. Independent integer binomials confirm the predicted outcome on all three digits of all 45 nonempty intervals. For columns 14 and 17 the third digit is 837,723,878, whose gcd with $N$ is 42,667. The repository's Fermat baseline verifies the same factors after one step on this chosen input. [Finite control](../tests/test_pascal_reduced_denominator.py)
