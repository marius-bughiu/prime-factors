# Which Pascal prefix sums collapse to one column?

For $N=943=23\cdot41$, take the first $L=\lfloor 2N/3\rfloor=628$ columns of Pascal row 942. Exactly 513 entries are coprime to 943, so the other 115 give $\gcd(115,943)=23$. A seemingly similar operation raises each signed entry to a power before summing. The resulting sum is 628 modulo 943 and has gcd 1. Both observations were made on the same prefix. [Direct integer controls](../tests/test_pascal_prefix_moments.py) · [Count decoder](how-a-count-of-pascal-columns-reveals-a-prime.md)

Write $S_k=(-1)^k\binom{N-1}{k}$. Choose any integer polynomial $G$, nonnegative weight index $j$ and prefix length $L$. Form the discrepancy

$$D_j=\sum_{k=0}^{L-1}\binom{k}{j}G(S_k)-\binom{L}{j+1}G(S_L).$$

Lean proves $N\mid(j+1)D_j$ for every positive $N$. The signed binomial recurrence makes $t(S_{t-1}-S_t)$ divisible by $N$. The difference of two evaluations of $G$ is divisible by the difference of its arguments. Summing by parts and using $(j+1)\binom{t}{j+1}=t\binom{t-1}{j}$ (for $t\ge1$) gives the result. When $\gcd(j+1,N)=1$, the weighted sum modulo $N$ contains exactly the information in the displayed endpoint expression. A nonzero discrepancy with $0<j+1<N$ requires a nontrivial gcd between $j+1$ and $N$, which can be tested before evaluating any Pascal entry. Computing the remaining endpoint coefficient can still be expensive. [Lean proof](../PrimeFactors/PascalPrefixMoments.lean)

In the example, use the product-only exponent $(N-1)!$. It gives the same residues as exponent 440, a common multiple of 22 and 40. An entry coprime to 943 gives 1. Each of the 115 remaining entries gives 575, which is 0 modulo 23 and 1 modulo 41. The signed endpoint gives 1 after exponentiation. This explains why adding the residues gives 628 while counting the coprime entries gives 513. [Matched observations](../tests/test_pascal_prefix_moments.py)

| Weight index $j$ | Weighted sum mod 943 | Endpoint expression mod 943 |
| ---: | ---: | ---: |
| 0 | 628 | 628 |
| 1 | 734 | 734 |
| 22 | 574 | 533 |

At $j=22$ the discrepancy gives 41 and the weight denominator $j+1$ gives 23. Repeated prime factors can require the entire multiplier. At $N=27$, $j=8$, $L=9$ and $G(X)=X$, the discrepancy is 3 modulo 27. Its smallest positive annihilating multiplier is 9. [Exact calculations](../tests/test_pascal_prefix_moments.py)

There is also a sharp boundary for ordinary powers of the index. The expansion of $k^d$ in the basis $\binom{k}{j}$ uses integer coefficients and only $j\le d$. For $N=pq$ with primes $p\le q$, every resulting weight denominator is coprime to $N$ when $d<p-1$. At $L=p$, the signed entries equal 1 modulo $N$ up to column $p-1$, and $S_p\equiv1-q\pmod N$. With $G(X)=X$ and weight $k^{p-1}$, the discrepancy is therefore $q\sum_{k=0}^{p-1}k^{p-1}\equiv-q\pmod N$ by Fermat’s little theorem. At 943 and degree 22 this gives 902. The threshold uses the smaller prime in the choice of weight. The tests also check 36,270 literal weighted prefixes over all moduli from 1 through 42, including prime powers and endpoints beyond the row. [Binomial boundary proof](../PrimeFactors/PascalPrefixMoments.lean) · [Ordinary-power controls](../tests/test_pascal_prefix_moments.py)
