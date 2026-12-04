# How much does perturbing the middle digit help?

Allow every integer correction of size at most $2^{128}$ to the midpoint of the middle digit, at every binary radix with positive high coefficient. **Fewer than one in $2^{355}$ eligible prime pairs yields a prime divisor this way.** The population is uniform over distinct sorted 1,024-bit primes whose product has 2,048 bits. Both the radix and the correction can be selected after seeing the product. [Lean population theorem](../PrimeFactors/RadixMidpointErrorPopulation.lean)

Write $N=pq=AB^2+SB+L$, where $B=2^k$, $k\ge1$, and $0\le S,L<B$. The count covers candidates $AB+u$ with $0\le u\le S$ and $|u-\lfloor S/2\rfloor|\le J$. It holds for every sign of the discriminant, including the negative case where the raw square root is clipped. [Original clipped case](how-often-can-clipping-the-radix-discriminant-help.md)

Suppose $p$ divides a candidate and write $q=cB+d$. Then $AB+u=pc$, so the digit $u=pc\bmod B$ is fixed once $p,c,B$ are fixed. Varying the midpoint by $J$ puts all feasible $S$ within $4J+1$ of one another. The identity $pd=(S-u)B+L$, together with $0\le L<B$ and $B\le p$, puts all feasible companions $q$ within $4J+1$ of one another as well. At most $2J+1$ odd integers fit in that interval. [Forced digit and partner identity](../PrimeFactors/RadixMiddleWindow.lean)

The same identity gives $pd<B^2$. The odd prime $q$ has $d\ge1$, which forces $512\le k\le1023$. Across those radices the sum of the possible quotient counts is less than $2^{513}$. Counting either orientation gives at most $2^{1537}(2J+1)$ eligible pairs meeting the entire menu. Substituting $J=2^{128}$ and dividing by the prime population gives the opening bound. [Prime population bound](../PrimeFactors/ChebyshevPrimeSample.lean)

At eight bits there are 148 eligible pairs. Counting each pair once across all radices gives the following exact sweep. The final column requires at least one successful width with a negative discriminant. [Independent census](../tests/test_radix_midpoint_error_population.py)

| Maximum correction | All successful pairs | With a clipped success |
| ---: | ---: | ---: |
| 0 | 2 | 2 |
| 1 | 5 | 5 |
| 2 | 8 | 8 |
| 4 | 18 | 14 |
