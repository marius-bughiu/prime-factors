# Two adaptive readings for eight sum bits

For a product `N = pq ≡ 1 mod 8` of distinct odd primes, suppose the public input is `N mod 256` and each question returns the parity of the inclusive Jacobi sum through `⌊jN/32⌋`. Choose the sign of `p+q` that makes it 2 modulo 8. **Two questions determine this signed sum modulo 256.** Every one of the 32 eligible public classes admits exactly four answers, each realized by arbitrarily large distinct primes. A single parity can distinguish at most two. [Decoder, cardinality and prime attainment](../PrimeFactors/AdaptiveByteReadings.lean)

First ask for numerator 4. The second numerator depends on the public remainder and the answer to the first question. The largest possible endpoint is `5N/32`. If the second numerator precedes the first, a forward scan can save the candidate prefix sums as it passes them. The two-question count describes the observations consumed by the decoder. Direct acquisition still scans a positive fraction of the product. [Adaptive numerator and scan bounds](../PrimeFactors/AdaptiveByteReadings.lean)

| N mod 32 | Second numerator after 0 | Second numerator after 1 | Last numerator needed with two questions | Last numerator if more questions are allowed |
|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 4 | 3 |
| 9 | 1 | 2 | 4 | 4 |
| 17 | 2 | 5 | 5 | 5 |
| 25 | 3 | 2 | 4 | 3 |

The order of the questions matters. A successful two-question tree must leave at most two possible outputs on each branch of its first question. Only numerators 4, 12, 20 and 28 pass this test on the prime-realizable residue examples, and all four give the same partition there. Two preselected questions would each need to pass the test, leaving both answers equal on those examples. **Three preselected questions suffice** within the same endpoint budget by taking 4 and both second-numerator alternatives for the public class. In classes 1 and 25, three earlier questions at numerators 1, 2 and 3 reduce the scan endpoint to `3N/32`. [Fixed-query obstruction and per-class endpoints](../PrimeFactors/AdaptiveByteReadings.lean)

These four products share the public residue 1 modulo 256. The columns show the integer Jacobi sums before taking their parities. Together they exhibit all four possible outputs in a single public class. [Independent enumeration and direct Jacobi sums](../tests/test_adaptive_byte_readings.py)

| N | Prime factors | Sum at 4/32 | Second numerator | Sum at second site | Signed factor sum mod 256 |
|---:|---|---:|---:|---:|---:|
| 1537 | 29 × 53 | 17 | 1 | 9 | 82 |
| 2305 | 5 × 461 | 19 | 1 | 18 | 210 |
| 3073 | 7 × 439 | 34 | 2 | 23 | 66 |
| 4097 | 17 × 241 | 20 | 2 | 8 | 2 |

The earlier fixed menu used four readings independent of the product class. On finer dyadic grids a different menu can shorten the scan toward one ninth of the product. The optimal counts in the table apply to individual raw width-32 parity questions. [Four fixed readings](../PrimeFactors/ThirtySecondSumMenu.lean) · [Finer-grid result](eight-sum-bits-at-the-first-ninth.md)
