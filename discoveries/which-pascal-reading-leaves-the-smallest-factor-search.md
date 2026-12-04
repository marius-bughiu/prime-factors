# Which Pascal reading leaves the smallest factor search?

On 1,027 small semiprimes, choosing a modulus to minimize the expected surviving **fraction of factor classes** left 2,467 integer candidates across the public factor intervals. Always choosing 31 left 2,500. Choosing the highest chance of a unique residue left 2,978. Each choice uses the public product before the reading. Narrowing the interval still requires the value of the reduced Pascal coefficient modulo the chosen prime.

## What to minimize

Let N = pq with distinct odd primes p < q < 2p. For a prime ℓ > 3 coprime to N, put a = 2N mod ℓ. The reading C is the canonical integer remainder of the binomial coefficient choose(N − 1, 2⌊√N⌋) modulo N. At the true class x = q mod ℓ, the label 2C mod ℓ equals x² − 3x + 2 − a/x. Taking the binomial coefficient directly modulo ℓ would give a different experiment. [Reading identity](../PrimeFactors/PascalReadingCurve.lean)

Write f(c) for the number of nonzero classes producing label c. If the true class is uniform, label c occurs with probability f(c)/(ℓ − 1) and retains the same fraction of all possible classes. The expected fraction left is therefore W/(ℓ − 1)², where W = ∑ f(c)². The denominator matters when comparing different primes. Counting singleton labels rewards a modulus for having many decisive outcomes even when its other outcomes leave a larger fraction of candidates.

There is a public formula W = ℓ − 4 + E − B. Here E counts the points on Y² + (3X + a)Y = X³, including the point at infinity. B counts the nonzero roots of x²(3 − 2x) = a. Each input has itself and up to two companions with the same label. The point count supplies the companions, and B corrects the double counting when the input is its own companion. The formula includes the singular parameter a = 1. These small public scores can be tabulated once per modulus. [Checked second moment and point-count formula](../PrimeFactors/PascalReadingSurvivors.lean)

## Actual factor intervals

The census uses every prime pair with 31 < p ≤ 251 and p < q < 2p. For each product all policies start with the same odd integers z in √N < z < √(2N) that are coprime to all five menu primes. This leaves 33,739 starting integers in total and includes the true q every time. Each policy chooses a prime before the experiment computes C. Larger primes win exact ties. The table counts every remaining integer, including composites. Each product has equal weight in the mean fraction.

| Choice | Mean residue fraction left | Products with one residue | Total integers left | Mean interval fraction left | Products with one integer |
|---|---:|---:|---:|---:|---:|
| 17 | 11.721% | 520 | 4,119 | 12.539% | 133 |
| 19 | 10.570% | 509 | 3,777 | 11.557% | 171 |
| 23 | 8.617% | 522 | 3,165 | 9.747% | 244 |
| 29 | 6.899% | 515 | 2,616 | 8.219% | 331 |
| 31 | 6.530% | 504 | 2,500 | 7.906% | 359 |
| Most singleton residues | 8.188% | **633** | 2,978 | 9.205% | 271 |
| Smallest expected residue fraction | **6.414%** | 546 | 2,467 | 7.776% | 370 |
| Smallest expected interval count | 6.415% | 565 | **2,351** | **7.338%** | **381** |

The last row scores the actual public interval. For each modulus it bins those integers by predicted label, then minimizes the sum of squared bin sizes. The same second-moment proof applies with the integers in the interval as the starting population. This implementation scans all starting integers for all five primes to compute that score. The extra setup is part of the cost. The census supplies C by evaluating the binomial coefficient at these small products. At 2,048 bits the direct product for this binomial coefficient has about 2√N numerator terms. The comparisons price the search after acquisition and leave the cost of obtaining C mod ℓ open. [Reproduce the census](../experiments/pascal_survivor_choice.py)

For 6,161 = 61 × 101, the canonical reading is 4,889. The minimum-fraction policy chooses 29 and retains one of 28 nonzero residues. The singleton policy chooses 19 and retains one of 18. Fixed 31 retains three of 30. Ordinary Fermat reaches the factors on its third midpoint test. The factors verify the local reading after the policies have chosen their moduli.

## Exact comparison in the uniform model

Take the nonzero parameter vector and the true factor-class vector independently and uniformly over the five prime fields. There are 5,322,240 parameter vectors. For each candidate modulus and parameter, count its winning vectors by multiplying the number of lower-scoring choices at the other primes, using the same tie rule. Average its local survivor fraction and singleton probability with those counts. The minimum-fraction policy leaves **6.2593%** on average and gives a singleton **55.1677%** of the time. The singleton policy leaves **8.0512%** and gives a singleton **63.0448%** of the time. Fixed 31 leaves **6.4519%** with **50.1111%** singletons.

For any one fixed prime ℓ > 3, the uniform mean fraction is (2ℓ² − 6ℓ + 6)/(ℓ − 1)³. The curve point counts sum to ℓ² across all nonzero parameters. Every nonzero x except 3/2 determines one nonzero tangent parameter, so the tangent counts sum to ℓ − 2. The uniform calculations describe residue vectors. The interval table directly measures the stated finite prime pairs. [Global point count](../PrimeFactors/PascalReadingGlobalLabels.lean) · [Survivor mass](../PrimeFactors/PascalReadingSurvivors.lean) · [Exact uniform enumeration](../experiments/pascal_survivor_choice.py)

A separate conditional theorem transfers the uniform mean to actual **prime** candidates in two specified full-width intervals. If the stated prime-count estimates hold for each unit progression at the interval endpoints, the mean fraction of upper-interval primes retained differs from the uniform prediction by at most the prediction times 2⁻²³⁸. This applies to policies choosing from the product residue vector and still assumes that the chosen reading is supplied. [Prime candidate transfer and hypotheses](../PrimeFactors/PascalMenuPrimeCandidates.lean)
