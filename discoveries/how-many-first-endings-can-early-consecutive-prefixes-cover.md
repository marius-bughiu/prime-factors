# How many factor endings can the first sixteen prefix readings cover?

Fix any unit product remainder modulo 65,537 and the corresponding odd remainder modulo 131,074. Suppose a rule sees the first **16 consecutive** Jacobi-prefix parity bits at that grid and names up to four possibilities for the first prime's remainder. It can cover **at most 13,120 of the 65,536 possible first endings**, or 20.02% rounded. At least 52,416 endings fall outside its guesses. This holds for every fixed product remainder and every such rule. [Checked example and population bound](../PrimeFactors/EarlyOddGridPopulation.lean)

The fraction uses equally weighted residue classes. At a fixed public product class *r*, choosing the first unit ending *a* fixes its partner at *r/a*. Each ordered row occurs for products of distinct primes above any chosen lower bound, by Dirichlet’s theorem on primes in arithmetic progressions. This existence statement gives no frequency estimate for a sample of primes at a prescribed bit width. [Prime realization](../PrimeFactors/EarlyOddGridPopulation.lean)

## Why consecutive sites repeat information

A numerator *j* gives an inclusive sum through ⌊jN/ℓ⌋ at grid width ℓ. For distinct odd primes *p* and *q*, removing the terms determined by the public product modulo 2ℓ leaves the sum modulo two of the canonical residue parities of *jp* and *jq* modulo ℓ. The same public adjustment applies to every row at this product residue. [Bridge to the signed measurements](../PrimeFactors/EarlyOddGridPopulation.lean)

For a single canonical ending *x*, all entries of the vector ⌊jx/ℓ⌋, for *j* from 1 through *K*, are nondecreasing as *x* increases. If two such vectors have equal integer sums, every corresponding entry agrees. There is a sharper count using the places where a vector can change.

1. Reflect *x* to the smaller of *x* and ℓ − *x*. At every proper positive site, reflecting one unit changes its residue parity by one. For a pair of factors, one bit records the combined reflection change.
2. The smaller representative lies below ℓ/2. Its floors change only when *x*/ℓ crosses a fraction *m/j* strictly between zero and one half with *j* ≤ *K*. The distinct fractions divide that interval into cells. The first 16 denominators give **39 distinct cuts and 40 cells**, with different representations of the same fraction counted once.
3. The two folded cells form an unordered pair. Along with the reflection bit, one more bit gives the parity of the sum of the two folded representatives. These data determine every corrected reading. [Folded columns and cell count](../PrimeFactors/EarlyOddGridPopulation.lean)

With 40 cells there are 820 unordered pairs allowing repetition, and at most 4 × 820 = 3,280 distinct words. Four guesses per word can therefore cover at most 13,120 first endings. Some words may be unreachable; the bound already gives each possible word its full four guesses. [Word and guess bounds](../PrimeFactors/EarlyOddGridPopulation.lean)

## Scope of the bound

For any odd prime width ℓ and *K* < ℓ, let *M* be one plus the number of distinct cuts. A list of at most *g* guesses covers at most *4g* × binomial(*M* + 1, 2) ordered first endings. The proof also gives *M* ≤ 1 + ⌊K(K − 1)/4⌋, so coverage is at most of order *g* × *K*⁴ when the width increases. With *K* fixed, this limits the covered fraction to a constant divided by ℓ − 1. [General bound](../PrimeFactors/EarlyOddGridPopulation.lean)

The result concerns the initial run of sites 1 through *K*. A schedule that chooses scattered numerators can capture information unavailable from these early sites. A direct scan to obtain the initial run still visits the integer positions through ⌊KN/ℓ⌋. [Separating schedules on odd grids](../PrimeFactors/OddGridSeparatingSchedules.lean)

## What this implies for actual 2,048-bit products

Let X = 2¹⁰²⁰. Take one prime p in (10X,13X] and one prime q in (13X,16X]. Every resulting product has 2,048 bits and counts once. Fix any odd product remainder modulo 131,074 which is coprime to 65,537. Assuming the explicit prime-count inequalities of Ernvall-Hytönen and Palojärvi at the three interval endpoints, **at most 20.020%** of these products can have the smaller prime's ending among any four guesses from the first sixteen actual readings. The same assumptions give more than 2²⁰⁰⁸ distinct products at each fixed public remainder. The measurements end at floor(16N/65,537), about one four-thousandth of the product. [Actual sample, membership and frequency proof](../PrimeFactors/EarlyOddGridPrimeFrequency.lean) · [Conditional progression bound, Corollary 2](https://arxiv.org/pdf/2003.01925#page=2)

The transfer counts actual primes in each residue class in each band and multiplies the two counts for the compatible pair. The ratio of any two class counts in the same band is at most (2⁴⁶⁰+1)/(2⁴⁶⁰−1). This prevents the small collection of successful modular rows from carrying substantially more weight in the prime sample. The external inequalities enter as hypotheses in Lean; the modular row count is unconditional. [Prime-frequency proof](../PrimeFactors/EarlyOddGridPrimeFrequency.lean)

A direct finite check at product remainder eight modulo 65,537 gives a sharper value for this particular modular population. Exactly 2,468 distinct sixteen-bit words occur. Even the best four guesses for each word cover just 9,872 of 65,536 ordered endings, or 15.06%. This finite result counts each residue once. [Independent census](../tests/test_odd_prime_prefix_recovery.py)
