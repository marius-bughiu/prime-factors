# How many odd-grid rows can survive the first third?

For **every odd prime denominator d**, the public unit product and its first ⌈d/3⌉ Jacobi-prefix parities leave **at most 192 possible ordered first endings modulo d**. Each first ending fixes the second by modular division. This cap holds for every attainable observation, including the rows for which a preliminary count has exceptions. Whether every such observation already determines the entire parity profile remains open. [All-row count](../PrimeFactors/OddPrefixThirdCompetitors.lean)

There are at most **48 distinct complete parity profiles** among those endings. If the observed first third is flat, its complete profile is already determined. Otherwise each surviving complete profile accounts for at least four different first endings, from swapping the pair and simultaneously negating it. [Complete-profile count](../PrimeFactors/OddPrefixThirdProfileCount.lean)

The bits come from inclusive prefixes through `floor(jN/d)` for a product of distinct odd primes coprime to d. Knowing the product modulo 2d removes the two public floor terms from each reading. The remaining bit compares the parities of the two least factor residues after multiplication by j. The theorem counts endings after those readings have been supplied. It charges ⌈d/3⌉ sites, and the final cutoff is near N/3. It gives no running time for acquiring exact prefixes of a supplied integer. [Measurement identity](../PrimeFactors/OddPrimePrefixRecovery.lean) · [First-third test for flat rows](when-the-first-third-detects-a-flat-parity-grid.md)

## Why a missed disagreement restricts the endings

For two proposed pairs (a,b) and (c,e), multiply the four sine values at angles `2πta/d`, `2πtb/d`, `2πtc/d` and `2πte/d`. A negative product means their parity bits disagree at site 2t modulo d. Reflection pairs the two halves of the grid. If there is no disagreement in the first third, the cosine of `4πt/d` is at most −1/2 whenever the sine product is negative. [Sine signs and exact site count](../PrimeFactors/OddPrefixSineSites.lean)

Set `V = 2(3+4cos(4πt/d))²−1`. Its absolute value is at most one on that omitted middle arc. Multiplying the signal by V and applying Cauchy–Schwarz gives an integer test. Let C(k) count the sixteen signed sums ±a±b±c±e at frequency k, giving each sum a coefficient of +1 for an even number of minus signs and −1 for an odd number. Define

```text
D(k) = 33C(k) + 24(C(k−2)+C(k+2)) + 8(C(k−4)+C(k+4))
B    = 33D(0) + 24(D(−2)+D(2)) + 8(D(−4)+D(4))
```

Agreement throughout the first third forces **D(k)² ≤ 512 + 16B for every k**. For example, an isolated nonzero coefficient at k forces a disagreement if the nine coefficients at 0, ±2, ±4, ±6, ±8 are nonpositive. This exact arithmetic uses a finite Fourier sum and requires no hypothesis about zeros of an L-function. [Window bound](../PrimeFactors/OddPrefixThirdWindow.lean) · [Integer test](../PrimeFactors/OddPrefixThirdSpectrum.lean)

Taking the all-plus frequency shows that surviving pairs satisfy one of two conditions. A nonempty subset sum of a,b,c,e lies in {0, ±1, ±2}, or one of four signed sums with an even number of minus signs lies in {0, ±2, ±4, ±6, ±8}. Signs related by global negation give the same second test. [Exact resonance alternatives](../PrimeFactors/OddPrefixThirdResonance.lean)

## Why the cap holds for every observation

First fix a reference row for which a, b and a+b all avoid {0, ±1, ±2}. The other twelve subset sums give 60 conditions. The four signed sums give 36 more. With common product r, substitute e=r/c into any of these 96 conditions. Clearing c gives a nonzero polynomial of degree at most two, with at most two roots in the prime field. That bounds the number of surviving first endings by 192. [Linear and quadratic root count](../PrimeFactors/OddGridHarmonicExceptions.lean) · [Count for a reference row](../PrimeFactors/OddPrefixThirdCompetitors.lean)

In a fixed product panel at most 18 first endings fail the reference-row exclusions. At most four arise from a itself and at most four from b. The five possible values of a+b supply at most ten more through quadratic equations. A class containing a suitable reference row inherits its cap, because every row in the class has exactly the same observations. A class entirely inside the exceptional set has at most 18 endings. [Exceptional population and all-row theorem](../PrimeFactors/OddPrefixThirdCompetitors.lean)

At denominator 1,009 the two proposed ending pairs (3,673) and (1,055,1,689) both have product 1 modulo 2,018. They agree through site 21. At site 22 their bits differ. The coefficient test certifies a difference within the first third from D(36)=33 and B=0, since 1,089 exceeds 512. The example uses chosen residue pairs. [Checked control](../PrimeFactors/OddPrefixThirdSpectrum.lean)

The chosen prime products 128,998,633 = 10,093 × 12,781 and 107,506,933 = 9,127 × 11,779 realize the nonconstant width-1,009 rows. Both products are one modulo 2,018. Their actual inclusive parities agree at the first 21 positions and differ at position 22. [Checked prime control](../PrimeFactors/OddPrefixThirdSpectrum.lean)
