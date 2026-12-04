# How many integers must a Pascal reading leave?

For **every** 2,048-bit product of two distinct odd primes p < q < 2p, one genuine Pascal reading at any of 17, 19, 23, 29 or 31 leaves **more than 2¹⁰¹⁵ integers** in the balanced interval √N < z < √(2N). Even supplying all five readings leaves at least **2⁹⁹⁸ integers**. Both bounds include only odd candidates coprime to all five primes. They require no assumption about prime distribution or about how the modulus was chosen. [Lean proof](../PrimeFactors/PascalIntervalMinimum.lean)

The bounds count integers compatible with this test, including composites. The interval here comes from the ratio q < 2p. If the factor widths are known separately, the upper endpoint can be capped at 2¹⁰²⁴ − 1. This can make the interval much shorter for products close to 2²⁰⁴⁸. The proof gives a separate bound in terms of the actual interval length for that situation.

## Counting complete periods

The five primes have product M = 6,678,671. Knowing the exact residue of q at one prime ℓ still permits 5,322,240/(ℓ − 1) complete unit residues modulo M. There are at least 177,408, attained when ℓ = 31. Each full unit residue has one odd representative in every block of length 2M = 13,357,342. A genuine label always accepts q's own class, and a label with more than one preimage can leave additional candidates. [CRT class count](../PrimeFactors/PascalFiveClassChooser.lean)

For an arbitrary interval (lo, hi], choose any k with (k + 1)·2M ≤ hi − lo. This guarantees k complete aligned blocks, allowing one block of slack for the endpoints. Knowing the exact local residue therefore leaves at least k·5,322,240/(ℓ − 1) odd candidates. Even knowing q mod M exactly leaves at least k. The latter observation also covers all five readings because they depend on q only through its five local residues.

At N ≥ 2²⁰⁴⁷, put s = ⌊√N⌋ and t = 2¹⁰²¹. Then s ≥ 5t and (s + 2t)² < 2N. Thus the original interval extends at least 2¹⁰²² integers beyond s, enough to take k = 2⁹⁹⁸. Multiplying by the smallest local multiplicity yields more than 2¹⁰¹⁵ candidates. The bound measures the information left by the readings. Further arithmetic can test or eliminate whole groups of these candidates. [Interval and actual-reading theorems](../PrimeFactors/PascalIntervalMinimum.lean)

## A bounded comparison

For 96,409 = 229 × 421, the same ratio-only interval contains 52 odd wheel candidates. With the canonical Pascal reading 87,761, the true label individually retains 11, 9, 7, 5 and 6 integers respectively in menu order. All five readings together retain only 421 in this small interval. Ordinary Fermat reaches the factors in 15 midpoint tests. These primes have eight and nine bits respectively. The full-width counts depend on the vastly larger interval containing many complete periods. [Reproducible interval counting](../experiments/pascal_interval_histogram.py)
