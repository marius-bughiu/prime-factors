# A gcd formula for the complete cubic coefficient plane

Given both distinct odd primes $p<q$, a fixed number of gcds counts all coefficient pairs modulo $N=pq$ at which both central cubic traces match. This gives a way to evaluate a proposed sampling strategy at a known prime pair without enumerating the $N^2$ choices. The formula requires the local primes. [Complete counting theorem](../PrimeFactors/CubicCoefficientGcdFormula.lean)

Write $m=p-1$, $g=\gcd(m,q-1)$, $M=p^2+p+1$ and $c=\gcd(3,m)$. For an integer $e$ put $D(e)=\gcd(M,e)-\gcd(c,e)$. Count the passing rows at the smaller prime in four disjoint classes.

| Cubic over the smaller prime | Number of local matches |
|---|---|
| Three distinct base-field roots | $A=[g^2+3\gcd(m,q^2-1)+2\gcd(m,q^2+q+1)-6g]/6$ |
| A base-field root and a quadratic conjugate pair | $B=[\gcd(p^2-1,q-1)+\gcd(p^2-1,q-p)-2g]/2$ |
| Irreducible | $C=[D(q-1)+D(q-p)+D(p+q+1)]/3$ |
| Repeated root | $g$ |

For the unrestricted coefficient plane, the number of global matches is $(A+B+C+g)^2$. Requiring distinct roots at each prime gives $(A+B+C)^2$. Reciprocity gives the same local total at the other prime, even though its individual splitting-type counts can differ. The partition accounts for actual coefficient pairs. Each split triple gives exactly one row. Each mixed row corresponds to two quadratic-field seeds, related by Frobenius. Each irreducible row corresponds to three conjugates. [Split correspondence](../PrimeFactors/CubicSplitCanonical.lean) · [Mixed correspondence](../PrimeFactors/CubicMixedCanonical.lean) · [Partition](../PrimeFactors/CubicCanonicalPartition.lean) · [Squared counts](why-cubic-central-traces-have-a-square-pass-count.md)

For $p=7,q=11$, the four entries are 2, 1, 6 and 2. They predict 121 unrestricted and 81 squarefree global matches, and direct enumeration verifies both. For $p=113,q=137$, the entries are 13, 8, 0 and 8, giving 841 unrestricted and 441 squarefree matches. For $157\cdot211=33{,}127$, the entries are 19, 0, 0 and 6, giving 625 unrestricted matches and 361 squarefree matches. A bounded replay enumerates every local coefficient pair for 32 prime pairs and checks actual product-index recurrences for four small products. [Independent formula tests](../tests/test_cubic_coefficient_gcd_formula.py) · [Row-by-row mixed census](../tests/test_cubic_mixed_canonical.py)
