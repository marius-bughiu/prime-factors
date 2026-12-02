# How rare are collisions for signed monic exponents?

Consider a 2,048-bit product `N=pq` of two distinct 1,024-bit primes. A proposed relation takes an exponent `E=N²+bN+c` and asks whether two different small positive integers acquire equal powers modulo either prime. Even if one can choose the most favorable exponent and integers separately for every product, the entire family covers only a small fraction of products at these sizes.

| Allowed integers | Allowed signed coefficients, independently | Fraction of eligible products admitting any match |
| --- | --- | --- |
| 1 through `2^256` | `−2^64 ≤ b,c ≤ 2^64` | less than **2⁻⁷⁹** |
| 1 through `2^16` | `−2^16 ≤ b,c ≤ 2^16` | less than **2⁻⁴¹⁵** |

A match means that some `1 ≤ v < u` in the specified range satisfies `u^E ≡ v^E` modulo `p` or `q`. Both coordinates agreeing also qualifies. Fractions use the uniform distribution on the eligible sorted prime pairs, which counts every distinct product once. The result uses finite arithmetic, including an unconditional lower bound on that population. [Population proof](../PrimeFactors/SignedMonicPowerPopulation.lean) · [Eligible pair count](../PrimeFactors/ChebyshevPrimeSample.lean)

## Why the partner prime has fewer choices

The inputs `u,v` are smaller than each prime. If their powers agree at `p`, the order of `u/v` modulo `p` divides both `p−1` and `E`. For such a divisor `d`, the congruence `p ≡ 1 mod d` makes `N ≡ q mod d`. It follows that `q²+bq+c ≡ 0 mod d`. Negative coefficients cause no difficulty since the proof verifies that the integer exponent is positive on the whole sample. [Partner congruence](../PrimeFactors/SignedMonicPowerPopulation.lean)

For a fixed exponent, split the possible orders at `T=2^J`. Below this cutoff, count the possible numerator and denominator inputs and the roots of the partner congruence. Above the cutoff, weight the root count at each modulus by the square of the number of possible multiples. The verified root-count estimates apply to **all** coefficient choices, even when the discriminant is zero or shares primes with the modulus. The final union uses `(2·2^K+1)²` signed choices when the coefficient height is `2^K`. Using `J=259` and `J=501` respectively yields the two bounds in the table. [Root-count estimates](how-many-residues-can-a-quadratic-keep.md) · [Weighted population argument](../PrimeFactors/AffinePowerLocalPopulation.lean)

## A bounded check where a match really occurs

The small census includes every product of two distinct 8-bit primes with a 16-bit product. It uses bases `1,2,3,4` and all 25 coefficient pairs with `−2 ≤ b,c ≤ 2`. Of the **148** products, **125** admitted a match. There were **404** incidences when each successful product and coefficient pair was counted once. The test checks each prime coordinate independently by modular exponentiation and by direct computation of the six ratio orders. These small frequencies help verify the definition of a match. The full-size bounds come from the proof. [Independent census](../tests/test_signed_monic_power_population.py)

One selected example is `47,083 = 197 × 239`. Its sole successful coefficient pair is `(−2,1)`, so `E=(N−1)²`. The four power values modulo 197 are all 1. Modulo 239 they are `1,36,75,101`. Another example, `33,823 = 149 × 227`, admits no match in the same menu. These results concern the specified exponent family and height ranges. They do not assign an individual probability to a supplied product. [Controls](../tests/test_signed_monic_power_population.py)
