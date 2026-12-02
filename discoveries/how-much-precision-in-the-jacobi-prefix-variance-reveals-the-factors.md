# How precisely must we know the Jacobi-prefix variance to recover the factors?

Let $N=pq$ for two distinct odd primes $p<q$. Compute the running sums of the signed Jacobi symbols $(j/N)$ over one full period. Write $V$ for the average squared distance of these $N$ running sums from their mean. The symbols and the definition of $V$ use only $N$. The direct calculation takes $N$ symbols. [Definition and finite variance theorem](../PrimeFactors/JacobiPrefixVariance.lean)

The exact identity $12NV=(N+1)^2-(p+q)^2$ gives the prime sum from an exact reading. The next equality expresses the unknown part in terms of the prime gap.

$$
 2N-4-24V=\frac{2((q-p)^2-1)}{N}.
$$

When $q<2p$, the right side is strictly between zero and one. Consequently $\lfloor24V\rfloor=2N-5$ for every such product. Doubling the resolution gives a genuine test of the gap. The integer $\lfloor48V\rfloor$ equals $4N-9$ when $4((q-p)^2-1)\le N$ and $4N-10$ otherwise. Both outcomes occur even among products congruent to 13 modulo 48 with the same prime gap of twelve. [Coarse and finer cuts](../PrimeFactors/JacobiVarianceFactorPrecision.lean)

| Product | Prime pair | Exact variance | $\lfloor24V\rfloor$ | $\lfloor48V\rfloor$ |
|---|---|---|---:|---:|
| 493 | 17 and 29 | $20160/493$ | 981 | 1962 |
| 589 | 19 and 31 | $28800/589$ | 1173 | 2347 |

An independent replay forms every running sum from the product and checks the rational variance in both rows. These small products were chosen to exercise both outcomes. [Exact signed-symbol replay](../tests/test_jacobi_prefix_mean_square.py)

For an approximation $v$ and a known upper bound $W\ge q$, the absolute error $|v-V|\le 1/(4W)$ suffices. Round the square root of $(N+1)^2/4-3Nv$ to the nearest integer to recover $m=(p+q)/2$. The two factors are $m\pm\sqrt{m^2-N}$. In particular, if both primes have 1,024 bits, an absolute error at most $2^{-1026}$ suffices. This is a sufficient accuracy bound. The proof gives a decoder for a supplied reading. How to obtain one that accurate cheaply from $N$ remains open. [Rounding and recovery](../PrimeFactors/JacobiVarianceFactorPrecision.lean) · [What truncated Fourier coefficients can certify](what-mean-square-error-can-certify-for-signed-jacobi-prefixes.md)
