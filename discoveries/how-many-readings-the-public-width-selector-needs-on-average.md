# How many readings the public width selector needs on average

For the 2,048-bit prime products defined below, the public selector uses **between 5.37356 and 6.884 Jacobi-prefix parity readings on average** to determine five low bits of the signed factor sum. Its worst-case allowance is 4,089. Starting at width 64, it doubles the width until the product remainder differs from 9. The mean number of doublings is between 0.18678 and 0.942. A direct scan to obtain the readings still visits `⌊3N/32⌋` positions. [Upper bound](../PrimeFactors/NinthSelectorMean.lean) · [Lower bound](../PrimeFactors/NinthSelectorLower.lean) · [Selector and scan endpoint](../PrimeFactors/ProductDependentNinthPrefix.lean)

The population gives equal weight to distinct products `N = pq ≡ 1 mod 8` with `10X < p ≤ 13X < q ≤ 16X` and `X = 2^1020`. The intervals order the factors, so every product contributes once. Lean takes the Bennett–Martin–O’Bryant–Rechnitzer prime-count bounds at the endpoints of both intervals, for residue classes modulo 128, as explicit hypotheses. [Prime population](../PrimeFactors/JointDyadicPrimeFrequency.lean) · [Endpoint assumptions](../PrimeFactors/LastGridPrimeFrequency.lean)

Among the 1,024 eligible ordered pairs of factor remainders modulo 128, 896 stop immediately and 64 require one doubling. The remaining 64 have product remainder 9 modulo 128. Within each of these 64 classes, fixing the first prime leaves at most one possible residue for the second prime if the product is to remain 9 at a finer modulus. Counting all integers in that residue and using the lower bound on the number of primes in the original class gives the following limits. [Spacing and prime counts](../PrimeFactors/NinthSelectorMean.lean)

| Modulus at which the product must still be 9 | Maximum fraction of eligible second primes in the fixed class |
|---|---:|
| `2^17` | 1/2 |
| `2^21` | 1/32 |
| `2^28` | 1/4096 |

Eleven doublings reach the first checkpoint. Charging four more doublings to the first fraction, seven to the second, and the full 2,042-doubling allowance to the third gives `11 + 4/2 + 7/32 + 2042/4096 < 14` in each exceptional class. The prime-count bounds control how much weight each class contributes to the actual product population. Applying those weights gives the mean depth bound. The first two possible doublings already force 192 refinements across the 1,024 residue pairs when the pairs have equal weight. Applying the lower prime-count bound to this work and the upper bound to the population gives the lower endpoint. The five initial readings and two readings added per doubling are all distinct. [Population-weighted mean](../PrimeFactors/NinthSelectorMean.lean) · [Exact count and mandatory refinements](../PrimeFactors/NinthSelectorLower.lean)

The mean describes a population. An individual input can require many more readings. For the deliberately chosen $2,326,537=1,399\cdot1,663$, the product is 9 modulo 32,768 and 32,777 modulo 65,536. The selector doubles ten times and takes 25 readings. Direct summation reaches 218,112 positions. The ordinary Fermat benchmark finds its factors in six square tests. This small example illustrates the selector and is outside the 2,048-bit population. [Checked example](../PrimeFactors/NinthSelectorLower.lean) · [Benchmark fixture](../benchmarks/cases.json)
