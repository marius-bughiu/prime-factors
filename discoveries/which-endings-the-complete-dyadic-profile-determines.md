# Which factor endings does a power-of-two prefix grid determine?

Let *d* be a power of two and let *N = pq* have two distinct odd prime factors. Suppose we know *N* modulo *d* and, for each numerator *j*, the parity of the sum of Jacobi symbols from 1 through ⌊jN/d⌋, inclusive. These data determine the two remainders of *p* and *q* modulo *d* **up to interchanging them and changing both signs together**. Every pair in this class gives the same readings. The result holds for all odd product remainders, including 3 and 5 modulo 8. [Checked equivalence and actual Jacobi readings](../PrimeFactors/AllOddDyadicProfiles.lean)

In fact, for *d* ≥ 4, the positive integer numerators strictly below *d*/4 already suffice. There are exactly *d*/4 − 1 such numerators. The parity at *j* = 0 is known to be zero. For example, at width 32, the first seven supplied parities suffice to determine the unordered endings up to their common sign. A direct scan that computes the readings stops at ⌊(d/4 − 1)N/d⌋. For any fixed *d* ≥ 8, this still grows linearly with *N*. The theorem assumes those readings are available and establishes which remainders they distinguish. [First-quarter theorem](../PrimeFactors/AllOddDyadicProfiles.lean)

## Why the first quarter suffices

For 0 ≤ *j* < *d*, the parity is the sum modulo two of three ordinary floors,

    f(d, j) = (⌊jN/d⌋ + ⌊jp/d⌋ + ⌊jq/d⌋) mod 2.

There are three ways to reuse these readings at width *d* = 2h. Even numerators give the half-width word, f(2h, 2i) = f(h, i). Full-period reflection gives f(2h, 2h − j) = f(2h, j) at each proper positive numerator. Finally, for odd *j* < *h*, adding the readings at *j* and *h* − *j* gives f(h, j) modulo two. In the last identity the constant is ⌊pq/2⌋ + ⌊p/2⌋ + ⌊q/2⌋, which is even for every two odd integers. Induction therefore fills the missing positions from the first quarter. [Three-floor identity](../PrimeFactors/TripledDyadicPrefix.lean) · [Floor reflection](../PrimeFactors/DyadicParityLaneCollapse.lean) · [Quarter reconstruction](../PrimeFactors/AllOddDyadicProfiles.lean)

To identify the pair, first align its endings at half the width by a swap or a common sign change. The new product remainder fixes whether the two upper bits agree. That leaves two possible lifts. If the coarse endings differ and do not add to *h*, a numerator distinguishes the lifts. If the coarse endings are equal, the remaining collision is a swap. If they add to *h*, the remaining collision is a swap followed by common negation. An earlier theorem for *N* ≡ 1 modulo 8 achieves the same ending classification with only *d*/8 scheduled readings, each below the first quarter for *d* ≥ 8. The all-odd theorem uses the complete first quarter and gives a uniform result across the four odd product classes. [Lift separation](../PrimeFactors/JacobiResidueLift.lean) · [Earlier scheduled result](../PrimeFactors/QuarterEndpointRecovery.lean)

## What happens at double the width?

Suppose we also learn *N* modulo 2d. Within one compatible ending class at width *d*, at most two classes at width 2d are possible. Given one representative (a, b) at the larger width, the other is (a + d, b + d), with both coordinates taken modulo 2d. Changing both upper bits this way preserves the product modulo 2d and every width-*d* parity. The two classes can genuinely differ. [Two-lift bound and sharpness](../PrimeFactors/AllOddDyadicProfiles.lean)

For a small prime example, take 35 = 5 × 7 and 3,811 = 37 × 103. Both products have remainder 35 modulo 64. Their factor remainders modulo 32 are (5, 7). Their width-32 prefix parities agree at every proper numerator, including a 1 at *j* = 1 and a 0 at *j* = 2. At width 64 the pairs are (5, 7) and (37, 39). A swap or a common sign change cannot turn one pair into the other. The checked example uses distinct primes in both products. [Prime control](../PrimeFactors/AllOddDyadicProfiles.lean)
