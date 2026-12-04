# How close can two equal Dedekind scores be?

For $N=pq$ with primes $p\le q$, two distinct unit numerators less than $p$ apart can have the same fractional score only if they are inverses modulo $N$. In particular, all positive unit numerators through $p$ have different fractional scores. If $q\le 2p$, this guarantees distinct fractional scores throughout the product-defined interval $1\le a\le\lfloor\sqrt{N/2}\rfloor$. This extends the interval on which equality can be ruled out. The earlier theorem on numerical *ordering* applies to a shorter interval. [Spacing proof](../PrimeFactors/DedekindScoreFibers.lean) · [Earlier ranking result](dedekind-lane-ranking.md)

Write $S(a,N)=12s(a,N)$ for the normalized Dedekind sum. Its fractional part agrees at $a$ and $b$ exactly when $N\mid(b-a)(ab-1)$. This classical criterion follows here for the repository’s Euclidean score from the congruence $NS(a,N)\equiv a+a^{-1}\pmod N$. When $0<b-a<p$, the difference is a unit modulo $N$, so $ab\equiv1\pmod N$. If also $1\le a<b\le p$, then $1<ab<N$, which excludes that possibility. [Proof for the Euclidean score](../PrimeFactors/DedekindScoreFibers.lean) · [Girstmair, equality criterion and its history](https://arxiv.org/pdf/2102.06374#page=2)

For distinct odd primes, the criterion permits either $b=a$ or $b=a^{-1}$ independently at each prime. The two choices coincide precisely when $a$ is $1$ or $-1$ there. Thus $g=\gcd(a^2-1,N)$ determines exactly how many numerators have the same fractional score as $a$. Counting the one-element and two-element local classes gives the following totals. [Fiber cardinality proof](../PrimeFactors/DedekindScoreFibers.lean) · [Existing total count of distinct modular traces](../PrimeFactors/SalieOrbit.lean)

| Condition on $g$ | Numerators with that fractional score | Number of such fractional scores |
|---|---:|---:|
| $g=N$ | 1 | $4$ |
| $1<g<N$ | 2 | $p+q-6$ |
| $g=1$ | 4 | $(p-3)(q-3)/4$ |

The whole score always agrees at $a$ and $a^{-1}$, by reindexing the classical sawtooth sum. In a four-member fractional class, the two inverse pairs may share a whole score or have different whole scores. Both outcomes occur at the shortest possible mixed gap on $403=13\cdot31$. Here “mixed” means the two arguments agree at one prime and are distinct inverses at the other. [Girstmair, full-score equality and nontrivial examples](https://arxiv.org/pdf/2102.06374) · [Lean-checked scores](../PrimeFactors/DedekindScoreFibers.lean)

| Numerators | Gap | First score | Second score | Difference |
|---|---:|---:|---:|---:|
| 28 and 41 | 13 | $5742/403$ | $5742/403$ | 0 |
| 121 and 134 | 13 | $15042/403$ | $-52662/403$ | 168 |

Each displayed score has full reduced denominator 403. At 403, 20 of the 70 four-member fractional classes keep all four exact scores equal. The other 50 divide into two inverse pairs. Direct tests use the sawtooth sum as an independent calculation and verify the fractional class counts on all 28 products of two distinct odd primes from 3 through 23. [Reproducible controls](../tests/test_dedekind_score_fibers.py)

A supplied mixed pair reveals a factor through $\gcd(b-a,N)$. Obtaining such a pair is the costly step. There are at most two mixed partners per unit, even before comparing whole scores. For $T$ independent uniform unit samples, the union bound gives probability at most $T(T-1)/((p-1)(q-1))$ of seeing any mixed pair. A fixed chance of success by uniform sampling therefore requires at least a constant times $\sqrt N$ observations on balanced products. The bound concerns uniform sampling and leaves open the cost of constructing a pair by another method. [Mixed-partner bound](../PrimeFactors/DedekindScoreFibers.lean)
