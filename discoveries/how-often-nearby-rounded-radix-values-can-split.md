# Can a small correction rescue the rounded radix formula?

For 530,263, increasing the formula's answer by one uncovers the prime 919. The uncorrected formula misses at every binary width. At full width, Lean bounds the benefit of trying many corrections at once. Among distinct 1,024-bit prime pairs whose product has 2,048 bits, fewer than one pair in $2^{303}$ has a dividing candidate within $2^{128}$ of the rounded answer when the corrected digit stays between zero and the observed middle digit. The width and correction may depend on the input. [Combined population theorem](../PrimeFactors/PerturbedRadixPopulation.lean)

## The one-step example

Write the product in radix 64 as $129\cdot64^2+29\cdot64+23$. The discriminant $29^2-4\cdot129\cdot23$ is negative. The formula therefore takes the midpoint digit 14. The candidate $129\cdot64+14=8270$ is coprime to 530,263. Increasing it to 8,271 gives $9\cdot919$, so a gcd recovers 919 and division gives 577. These are deliberately selected ten-bit primes. The benchmark independently finds and certifies both in 20 ordinary Fermat midpoint checks. [Executable example](../tests/test_rounded_radix_corrections.py)

## What limits the corrections

Write $N=pq=AB^2+SB+C$ with $B=2^k$, $A>0$ and $0\le S,C<B$. If $p\ge B$ divides a candidate $AB+u$ with $0\le u\le S$, the only possible multiple is $p\lfloor q/B\rfloor$. Substituting it gives $p(q\bmod B)=(S-u)B+C$. Every admissible binary width on this prime population satisfies $B\le p,q$. [Proof of the forced multiple](../PrimeFactors/RadixMiddleWindow.lean)

When $S^2\ge4AC$, let $u_0$ be the rounded larger root. Lean proves $S-u_0\le\lfloor\sqrt{AC}\rfloor$, including the rounding boundary at a repeated root. Moving $u$ down at most $J$ gives $S-u\le\lfloor\sqrt{AC}\rfloor+J$. The identity above then restricts the low bits of the companion prime $q$. Counting the resulting pairs across every width and either dividing prime gives at most $2^{1718}$ pairs, even for $J$ as large as $2^{682}$ and every upward move through $S$. [Rounded root bound](../PrimeFactors/RadixSmallCompanion.lean) · [Count across widths](../PrimeFactors/RoundedRadixNeighborhoodPopulation.lean)

When $S^2<4AC$, the rounded answer uses $u_0=\lfloor S/2\rfloor$. Here the number of eligible pairs is at most $2^{1537}(2J+1)$. Adding the two counts and taking $J=2^{128}$ gives the stated fraction. This limits one way of using the product's digits. Other formulas for choosing a candidate have their own coverage. [Midpoint count and small census](how-much-does-perturbing-the-middle-digit-help.md) · [Lower bound on the number of eligible prime pairs](../PrimeFactors/ChebyshevPrimeSample.lean)
