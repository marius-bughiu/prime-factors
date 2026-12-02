# Which different factor endings give the same early readings?

At grid denominator **65,537**, the first **624** inclusive Jacobi-prefix parity readings can all be zero for each of four different unordered pairs of factor endings. All four have the same public product remainder, 105 modulo 131,074. Even allowing a common change of sign leaves four distinct possibilities.

| Smaller ending | Partner ending | A checked prime product with this pair |
| ---: | ---: | --- |
| 1 | 105 | 1,703,963 × 1,704,067 = 2,903,667,117,521 |
| 3 | 35 | 4,194,371 × 4,194,403 = 17,592,882,305,513 |
| 5 | 21 | Exists above every prescribed prime-size threshold |
| 7 | 15 | Exists above every prescribed prime-size threshold |

For both explicit products Lean checks primality and proves the entire 624-bit word is zero from the general prefix identity. The factors in each example are close together. These examples demonstrate ambiguity in the readings. They make no demand on a factoring algorithm. Swapping the two factors and negating both endings give **16 distinct ordered first endings** among the 65,536 units. Additional endings can survive. [Checked example and measured controls](../PrimeFactors/OddPrefixDivisorObstruction.lean)

## Why the readings coincide

Choose any positive integer H, an odd positive integer R ≤ H and an odd prime grid denominator d > 2H. Supply the inclusive prefix parities at positions ⌊jN/d⌋ for j from 1 through ⌊d/H⌋, along with the public product residue R modulo 2d. For each divisor a of R, put b = R/a. The two positive endings a and b are odd and at most H.

The modular column at site j is the parity of the least nonnegative residue of ja modulo d. For j < d in this window, ja and jb are strictly below d. Indeed each is at most d, and equality would make the prime d divide j or one of the endings. Both columns therefore equal the parity of j and their sum vanishes. Simultaneous negation preserves their sum. The two public floor terms converting this sum to the inclusive Jacobi-prefix parity also cancel. At the endpoint j = d, which can occur here only for H = R = 1, both modular columns vanish and the two public floor terms are each one. [Modular columns and public floor terms](../PrimeFactors/EarlyOddGridPopulation.lean) · [Endpoint proof](../PrimeFactors/OddPrefixDivisorObstruction.lean)

If R has τ(R) positive divisors, all τ(R) first endings lie below d/2. Their negatives lie above d/2, so the common word retains **at least 2τ(R) ordered endings**. Representatives a ≤ b identify only swapped pairs. At least τ(R)/2 inequivalent pairs therefore survive. The theorem on primes in arithmetic progressions realizes every listed ending pair by distinct odd primes as large as desired. The constructed products share their supplied residue and readings. Their magnitudes can differ. [Counting and prime realization](../PrimeFactors/OddPrefixDivisorObstruction.lean)

Taking R to be the product of k distinct odd primes gives 2ᵏ divisors. For H = R and **every** prime denominator d > 2H, this yields at least 2ᵏ⁺¹ ordered endings. Thus a bound independent of H cannot hold at every scanned fraction. For H = 3 this construction supplies only one unordered class for each allowable R, so it leaves the first-third uniqueness question open. A separate upper bound limits the number of ordered endings for each fixed fraction. [Upper bound](how-many-odd-grid-endings-can-survive-a-short-scan.md) · [First-third question](how-many-odd-grid-rows-can-survive-the-first-third.md)
