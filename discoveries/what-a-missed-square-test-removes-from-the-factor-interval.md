# What a missed square test removes from the factor interval

One failed Fermat test on **48,443** supplies enough information to leave just **251** among 14 candidate integers. Dividing gives the other factor, **193**. The rule uses the square root already taken for that failed test and two integer divisions. An ordinary Fermat search reaches the split on its second square test. Both methods start from the product and the knowledge that each prime has eight bits. [Lean proof](../PrimeFactors/FermatFrontier.lean) · [Experiment](../experiments/fermat_frontier.py)

## Two different cutoffs

Let $N=pq$ with distinct odd primes $p<q$. Start at $s+1$, where $s=\lfloor\sqrt N\rfloor$. Suppose the first $j$ consecutive Fermat midpoints have failed. The last trial at $a=s+j$ has already computed $D=a^2-N$ and $r=\lfloor\sqrt D\rfloor$. The true midpoint $(p+q)/2$ is an integer at least $a+1$. Every trial value $z>\sqrt N$ must therefore satisfy the following inequality to remain a possible larger factor.

$$z^2+N\ge 2(a+1)z
\quad\Longleftrightarrow\quad
z>a+1+\left\lfloor\sqrt{D+2a}\right\rfloor .$$

The floor uses the integer just below the next discriminant. This keeps the true factor when the very next midpoint succeeds. Reusing $r$ immediately rules out all $z\le a+r$, the exact cutoff for the weaker inequality $z^2+N>2az$. The earlier [gap bound](how-a-failed-fermat-trial-limits-the-width-cap.md) spends one further square root and discards through $a+1+\lfloor\sqrt{j(2s+j+2)}\rfloor$.

## Reusing the remainder

Put $R=D-r^2+2a$. Choose $w=2^{\lceil\operatorname{bitlength}(R)/2\rceil}$, so $R\le w^2$. Two divisions give

$$
u=\min\left(w,\left\lfloor\frac{R}{2r+1}\right\rfloor\right),\qquad
k=\left\lfloor\frac{R}{2r+u}\right\rfloor .
$$

Since $R\ge2r+1$, both possible values of $u$ are positive. If the division sets $u$, then $k\le u$ because $2r+u\ge2r+1$. If $u=w$, use $R\le w^2$ to get the same conclusion. Thus $k(2r+k)\le k(2r+u)\le R$, which proves $r+k\le\lfloor\sqrt{D+2a}\rfloor$. We may discard through **$a+1+r+k$**. The calculation uses no binomial reading.

On 48,443 the first miss has $a=221$, $D=398$, $r=19$ and $R=479$. We get $u=12$, $k=9$ and a cutoff of **250**. Among odd integers through 255 coprime to 17, 19, 23, 29 and 31, only 251 remains. The older bound leaves 245, 249 and 251. Checking divisibility is part of the final recovery.

## How often does it help?

We used all 204 pairs of primes $31<p<q\le251$ of common bit width $b$ with $N$ of width $2b$. Of those products, 91 miss the first trial. The table counts every failed prefix separately, so a product can occur at several lengths. Each starts from the odd, coprime candidates in $(s,2^b-1]$. [Reproduce the counts](../experiments/fermat_frontier.py)

| Cutoff | Additional arithmetic for the cutoff | Integers left across 240 prefixes |
|---|---|---:|
| Initial interval | None | 5,308 |
| Last root alone | One addition | 3,024 |
| Earlier gap bound | One square root and setup | 2,476 |
| Reused remainder | Two divisions, a bit-length bound and additions | 2,309 |
| Exact next bound | One square root and setup | 2,248 |

The two divisions left fewer candidates than the earlier gap bound on 145 prefixes, the same count on 76 and more on 19. They gave the exact cutoff on 168 prefixes and the same surviving set as the exact cutoff on 200. This compares candidate counts. Division, square roots, and screening the remaining candidates have different costs.

On the synthetic 2,048-bit input `sparse-product-positions-2048`, using only the public product and factor widths, 256 misses discard about $5.85\times10^{-153}$ of the initial candidate integers with the two divisions. The number discarded has 515 bits, but the count left still has **1,021 bits**. A full-width search remains out of reach by this method. The driver checks the five interval totals against an independent count by inclusion-exclusion. [Input](../benchmarks/sparse-product-positions.json) · [Endpoint counting](counting-pascal-candidates-without-scanning-the-interval.md)
