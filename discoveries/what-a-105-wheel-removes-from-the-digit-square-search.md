# How many square tests can the primes 3, 5 and 7 rule out?

For a product below $2^{2048}$ whose canonical signed binary expansion has at least 672 occupied positions, a modular test keeps **22.85714% of its digit assignments, within 0.000025 percentage points**, provided the product is coprime to 105. The bound holds for each such product. A surviving assignment still needs an exact square test. [Lean theorem](../PrimeFactors/SignedBandWheelSpacing.lean)

## What is being counted?

Each occupied signed digit goes into one of three groups. Call the sums of the first two $s,t$ and put $r=N-s-t$. If $r^2-4st$ is an integer square and both selected groups have nonzero sums, the shifted roots give a proper factor of $N>3$. First reducing the discriminant modulo $105=3\cdot5\cdot7$ can eliminate assignments cheaply. The rate above counts **all $3^h$ ordered assignments** of the $h$ digits, including empty groups. It describes how many pass the modular test, before sign, nonempty-group and exact-square checks. [Square-to-factor proof](when-a-square-from-two-digit-bands-certifies-a-factor.md)

There are $105^2$ residue pairs $(s,t)$. When $N$ is coprime to 105, exactly 2,520 of them pass, a fraction of $8/35$. Actual assignments can visit some pairs more often than others. To bound that difference, the proof uses the fact that consecutive exponents cannot both appear in a canonical signed binary word. Powers of two repeat modulo 105 after 12 positions. Bounding each neighboring pair of positions limits how much a single frequency in the residue counts can contribute. Lean checks the finite inequalities for all 104 nonzero coordinate frequencies and proves the following absolute errors.

| Minimum occupied positions | Distance from $8/35$ in percentage points |
| ---: | ---: |
| 544 | Less than 1 |
| 600 | Less than 0.01 |
| 672 | Less than 0.000025 |

The accompanying exact rational calculation keeps a separate bound for each frequency. At 512 occupied positions it puts the passing fraction below 23.106%. When the spacing and width restrictions are dropped, a separate estimate for any word of at least 512 signed powers of two puts the passing fraction between 20.736% and 24.978%. Both computations use outward rounding. [Spacing calculation](../experiments/signed_band_wheel_spacing.py) · [Arbitrary-word calculation](../experiments/signed_band_wheel_limit.py)

## What does the saving cost on a small example?

The canonical word of $547{,}531=557\cdot983$ has nine occupied positions. We enumerated its assignments to compare the work of the filters. An unordered pair of groups gives two ordered square hits. Each filter preserved both. The nine-digit example illustrates the cost of the filter below the word lengths in the theorem.

| Filter | Integer square roots | Modular bucket tests |
| --- | ---: | ---: |
| No modular filter | 14,142 | 0 |
| Modulo 3 | 8,990 | 81 |
| Modulo 15 | 5,540 | 3,888 |
| Modulo 105 | 3,068 | 18,954 |

The unfiltered enumeration had 18,660 nonempty assignments. The filtered runs each built 243 prefix assignments and 81 suffix assignments, then reused compatible suffix buckets. The largest filter avoided 11,074 square roots, at a cost of 18,954 modular tests plus the bucket setup. The comparison counts operations. Their relative runtime depends on the integer sizes and implementation. [Reproducible comparison](../experiments/signed_band_wheel_limit.py)

## How far does a larger wheel go?

For any fixed positive target fraction $\varepsilon$, Lean proves that an odd squarefree modulus and a word length can be chosen in advance so that **every** longer word on every semiprime keeps less than $\varepsilon$ of its assignments. It also holds for any input coprime to the modulus. The proof chooses enough primes to account for the two that could divide a semiprime. It suffices to take the length threshold to be the first integer greater than $2m^4/\varepsilon$ for the chosen modulus $m$.

The limit in the other direction matters for factoring. For each fixed odd $m\ge2$ and every word of length $h>2m^4$, more than $3^h/(2m^2)$ assignments survive. Thus increasing any fixed wheel can save a constant fraction of the work, while the number of remaining assignments still grows exponentially. The bounds establish neither the existence of an exact square nor a fast way to locate one. [Universal upper bound and exponential lower bound](../PrimeFactors/SignedBandWheelLimit.lean)
