# Stopping when the five-bit prime sum is known

A shared prefix scan can stop as soon as the observed parities leave only one possible signed factor sum modulo 32. At width 128 the mean stopping fraction is **3.7661%–3.7717%** over the specified population of 2,048-bit prime products. The guaranteed cutoff is still `15/128`, or 11.71875%. Six eligible ordered pairs of factor endings out of 1,024 need that last step. [Decoder and exact stopping counts](../PrimeFactors/NinthPrefixStopping.lean) · [Transfer to actual primes](../PrimeFactors/NinthStoppingPrimeFrequency.lean)

Given `N ≡ 1 mod 8`, start with its public remainder modulo 128. List each of the 64 odd possibilities for the first prime ending and recover the second ending by modular inversion on that remainder. For each pair, choose the sign of their sum that makes it 2 modulo 8. Read successive Jacobi-prefix parities through `⌊jN/128⌋` and discard pairs inconsistent with each observation. The scan stops when all surviving pairs have the same signed sum modulo 32. The table depends only on the public remainder. At any ambiguous step, the preceding readings still allow two different answers in this residue model. [Construction and proof on actual sums](../PrimeFactors/NinthPrefixStopping.lean)

For `1,073 = 29 × 37` the scan takes 41 positions, stopping at numerator 5 with signed sum 2 modulo 32. For `697 = 17 × 41` it takes 43 positions, stopping at numerator 8 with answer 26. The selected hard pair 133,897 and 3,849 reaches numerator 15 on both inputs. This policy requires only the positions up to its own stopping point. [Direct Jacobi scans](../benchmarks/ninth-prefix-stopping.json)

| Grid width | Eligible ordered pairs | Mean endpoint fraction over equally weighted endings | Largest required numerator |
|---:|---:|---:|---:|
| 64 | 256 | 5.6030% | 8 |
| 128 | 1,024 | 3.7689% | 15 |
| 256 | 4,096 | 2.5085% | 29 |
| 512 | 16,384 | 1.5548% | 57 |

These four rows come from independent bounded enumerations. Lean checks the width-128 decision and its entire stopping histogram. Its 1,024 ending pairs use a total of 4,940 cutoff numerators, giving an exact uniform mean of `1235/32768` of the product. The population theorem weights the same endings by actual prime counts. [Bounded enumeration and replay](../experiments/ninth_prefix_stopping.py) · [Stopping histograms](../benchmarks/ninth-prefix-stopping.json)

For the real-prime mean, set $X=2^{1020}$ and take all prime pairs $10X<p\le13X$ and $13X<q\le16X$ for which $pq\equiv1\pmod8$. The intervals order the primes, so each product is counted once. The published prime-count bounds are explicit premises in Lean. The mean is the arithmetic average of each product's endpoint fraction $J/128$. Even the earliest possible nonempty case here stops at $2N/128$, requiring at least $2^{2041}$ direct positions. [Population theorem](../PrimeFactors/NinthStoppingPrimeFrequency.lean) · [Interval definitions and analytic assumptions](how-often-six-prefixes-determine-the-signed-sum.md)
