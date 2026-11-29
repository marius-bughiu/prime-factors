# Four equally likely signed sum bytes

Fix any product remainder `r ≡ 1 mod 8` modulo `2ʰ`, with `h ≥ 8`. Give all odd first-factor remainders `a` equal weight. Each has exactly one partner `b = r/a mod 2ʰ`. Choose the sign of `a+b` that makes it 2 modulo 8. **Each of the four possible signed sums modulo 256 occurs on exactly one quarter of these ordered pairs.** At eight bits the count is 32 out of 128. At every larger precision it is `2^(h−3)` out of `2^(h−1)`, even after fixing all those additional product bits. [Exact counts for every precision](../PrimeFactors/AdaptiveByteFrequency.lean)

The two width-32 adaptive prefix readings have the same four equal weights. For example, when the product is 1 modulo 32, the sixteen odd first residues split as follows. Each numeral in the first column is the parity of one answer. [Two-reading decoder](../PrimeFactors/AdaptiveByteReadings.lean)

| First and second answers | First factor mod 32 |
|---|---|
| 00 | 1, 15, 17, 31 |
| 01 | 7, 9, 23, 25 |
| 10 | 5, 13, 19, 27 |
| 11 | 3, 11, 21, 29 |

Lean checks the same four-per-transcript count in the other three eligible product classes modulo 32. Each odd first residue has `2^(h−5)` lifts to the finer modulus. Taking the uniquely determined partner commutes with reducing back modulo 32, so all those lifts preserve the transcript. At a fixed product byte the decoder maps its four transcripts to four distinct signed sums. The first answer is a fair bit, and the second is still fair after observing the first. Any guess based only on the product remainder has success probability at most one quarter. [Transcript count and guessing bound](../PrimeFactors/AdaptiveByteFrequency.lean)

The sample space matters. Among distinct primes below 64, the only increasing pair whose product is 1 modulo 256 is `29 × 53`. Its signed byte is 82. Arbitrarily large primes realize each of the four possible outcomes, but a frequency for a particular prime range requires its own count. An earlier result treats the unsigned sum modulo 32 and gives separate prime-population estimates under stated counting hypotheses. [Small-prime control](../PrimeFactors/AdaptiveByteFrequency.lean) · [Prime attainability](../PrimeFactors/AdaptiveByteReadings.lean) · [Unsigned sum populations](../PrimeFactors/FourDyadicSumBranches.lean)
