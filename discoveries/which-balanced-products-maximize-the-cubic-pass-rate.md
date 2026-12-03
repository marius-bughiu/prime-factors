# Which balanced products give the highest cubic pass rates?

Fix a product of two distinct 1024-bit primes. Draw the two coefficients of a monic cubic with constant term −1 uniformly modulo that product. What is the chance that its two central trace congruences both pass? One family of products gives a probability extremely close to **1 in 1,296**. Every product outside that family has a probability below a value extremely close to **1 in 5,184**. The first family can be recognized by a single integer square root of the public product. [Pointwise theorem](../PrimeFactors/CubicReciprocalRateGap.lean)

Compute `t = isqrt(24N + 1)`. The high family is exactly the set for which **both** `t² = 24N + 1` and `t mod 12 = 5`. For example, 13 × 19 gives the square root 77, which passes both checks. The product 19 × 29 also gives a square, with root 115, which has residue 7. These small products illustrate the sign test. The sharp probability bounds below concern large primes. The earlier square-root readout in the library describes these two signs. [Square-test equivalence](../PrimeFactors/CubicReciprocalRateGap.lean) · [Earlier square-root formulas](../PrimeFactors/JacobiFourUpper.lean)

## Finite bounds at the target width

Write ε = 2⁻¹⁰⁰⁶. Each row of the table applies to **each fixed product** satisfying its condition. It covers both uniform sampling of all coefficient pairs and uniform sampling conditioned on the cubic having distinct roots at each prime.

| Product condition, with the smaller prime first | Probability that both traces pass |
| --- | --- |
| The public test passes | Strictly between 1/(36+ε)² and 1/(36−ε)² |
| The public test fails | Strictly below 1/(72−ε)² |
| The factors have the form 3g+1 and 4g+1 | Strictly between 1/(72+ε)² and 1/(72−ε)² |

There are certified 2048-bit products in both narrow intervals. For the first interval take g = 2,576,982,697 × 2⁹⁹¹ and the two integers 2g+1 and 3g+1. For the second take g = 1,933,149,104 × 2⁹⁹¹ and the two integers 3g+1 and 4g+1. Lean checks all four primality certificates, factor widths, product widths and probability intervals. The examples were selected to realize the two families. Infinitely many prime pairs of either shape would be a further result. [Full-width certificates and probabilities](../PrimeFactors/CubicReciprocalRateExamples.lean)

## Why the constants are 36 and 72

Let g = gcd(p−1,q−1). Write p−1 = ag and q−1 = bg with p < q. The common bit width implies a < b < 2a. In particular a = 1 is impossible. The smallest possible product ab is 6, attained only by (2,3). The next is 12, attained by (3,4). On the first family 24N+1 = (12g+5)². Conversely a square with the specified root residue expresses N as (2g+1)(3g+1). The ordering and primality of the two factors identify them uniquely. [Arithmetic and square certificate](../PrimeFactors/CubicReciprocalRateGap.lean)

Let H be the number of local matching coefficient pairs at the smaller prime, under the sampling convention in use. Reciprocity makes the number of passing pairs modulo N exactly H². The sample size is N² when all pairs are allowed, and (p²−p+1)(q²−q+1) under the distinct-root condition. [Reciprocity and the two sampling denominators](../PrimeFactors/CubicReciprocalPopulation.lean)

For the lower bound, take the g nonzero elements of the smaller field fixed by raising to the partner exponent. Every three-element subset of product one gives a distinct, passing cubic. The number of such subsets is (g²−3g+2 gcd(g,3))/6. Counting the other splitting types and the fixed repeated-root cases gives the following bounds under either convention.

$$
g^2-3g \;\le\; 6H \;\le\; g^2+3p+12q+6g.
$$

After scaling by the product, the leading term for the square root of the probability is 1/(6ab). The proof controls the error at finite p. For every integer L ≥ 1 with 100,000L ≤ p, the three probability bounds in the table hold with ε = 1/L. Every 1024-bit prime permits L = 2¹⁰⁰⁶. [Stationary count and injection](../PrimeFactors/CubicReciprocalRateCounts.lean) · [Precision bounds](../PrimeFactors/CubicReciprocalRateGap.lean)

## How often the high family occurs

Under uniform sampling of all unordered pairs of 1024-bit primes giving a 2048-bit product, the fraction in the high family is **below 2⁻¹⁰⁰³**. Write X = 2¹⁰²³. Oddness puts the pair in the form (4h+1, 6h+1). The upper endpoint for q and the lower endpoint for N place h between ⌊2X/7⌋−1 and ⌊X/3⌋. Each h gives at most one pair. Comparing this interval size with the library’s unconditional lower count of eligible products proves the bound. [Population bound](../PrimeFactors/CubicReciprocalRateFrequency.lean) · [Eligible prime population](../PrimeFactors/ChebyshevPrimeSample.lean)

The square test costs one multiplication by 24, an integer square root, a square comparison and a residue modulo 12. On the high family, the earlier square-root formulas already recover the factors. A negative result supplies a ceiling on the cubic pass rate. Each actual draw of coefficients still requires evaluating its two trace congruences. [Earlier readout](../PrimeFactors/JacobiFourUpper.lean) · [Trace evaluation](../PrimeFactors/CubicPartnerReadings.lean)
