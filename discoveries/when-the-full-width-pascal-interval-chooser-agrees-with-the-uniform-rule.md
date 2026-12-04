# When the full-width Pascal interval chooser agrees with the uniform rule

For a product `N`, take the binomial coefficient `choose(N − 1, 2⌊√N⌋)` and reduce it modulo `N`. Suppose we can ask for one remainder of that value, choosing the modulus from 17, 19, 23, 29 and 31. Which prime leaves the fewest candidate integers on average? Once there are **more than 16,934,400 eligible integers**, counting the exact interval and looking up the uniform residue scores give **the same complete ranking**. For a balanced 2,048-bit semiprime the ordinary interval always clears that threshold. Knowing that both factors have 1,024 bits permits a narrower interval. One public Fermat square test then either splits the product or guarantees the same ranking in the narrower interval. [Interval stability proof](../PrimeFactors/PascalIntervalStability.lean) · [Width-aware proof](../PrimeFactors/PascalWidthChoice.lean)

## What is being minimized

For product `N` coprime to the five observation primes, use the public parameter `a=2N mod ℓ`. A candidate `x` predicts the doubled reading `x^2-3x+2-a/x mod ℓ`. If two candidates predict the same reading, observing it leaves both in play. The score is the probability that two independent uniform draws, with replacement, predict the same reading. Equivalently, it is the average fraction of candidates surviving when the true candidate is drawn uniformly. The interval calculation draws from odd integers coprime to all five primes. The simpler field calculation draws from all nonzero residues modulo the chosen prime. Computing either ranking requires only the product. Applying the resulting filter requires the observed remainder of the once-reduced Pascal coefficient. [Exact interval histograms](counting-pascal-candidates-without-scanning-the-interval.md) · [Reading formula](../PrimeFactors/PascalReadingCurve.lean)

## How large must the interval be?

Write `T` for the number of eligible integers. For a fixed observation prime, the populations of two nonzero residue classes differ by at most 16. Oddness fixes one class modulo `2ℓ`, and removing multiples of the other four primes gives 16 terms by inclusion–exclusion. Each term counts one arithmetic progression in the interval. Changing the class changes its count by at most one. A reading can come from at most three residue classes because its equation is cubic. Together these facts bound the difference between the two scores by `96/T`. This estimate works for any nonempty interval, including those with too few candidates to guarantee agreement. [Score error proof](../PrimeFactors/PascalIntervalStability.lean)

Distinct primes in this menu never have the same uniform score. The smallest possible gap is `1/88,200`, attained at modulus 29 with parameter 1 and modulus 31 with parameter 3. Their respective scores are `27/392` and `31/450`. Two errors totaling at most `192/T` cannot reverse a comparison once `T>192 × 88,200`. Looking up five public scores therefore suffices to select the exact minimizer. An endpoint histogram still gives the exact number of survivors for a supplied reading. [Separation and ordering proofs](../PrimeFactors/PascalIntervalStability.lean)

## The width restriction and two controls

The usual larger-factor interval is `⌊√N⌋ < x ≤ ⌊√(2N − 1)⌋`. For `N ≥ 2^2047` it contains more than `2^1015` eligible integers. When both primes have 1,024 bits, cap the upper endpoint at `2^1024-1`. Test the first midpoint `A=⌈√N⌉`. If `A^2-N=b^2`, the two proper factors are `A-b` and `A+b`. If that test misses, the capped interval still contains at least `2^505` eligible integers. The ranking guarantee therefore holds after just one failed square test, including products near the top of the width range. [Candidate floor](../PrimeFactors/PascalWidthFermatFloor.lean) · [Chooser corollary](../PrimeFactors/PascalWidthChoice.lean)

| Product and interval | Eligible integers | Best prime by uniform score | Best prime by exact interval score |
| --- | ---: | ---: | ---: |
| `1,591=37 × 43`, usual interval | 7 | 31 | 29 |
| `998,244,359,987,710,471=998,244,353 × 1,000,000,007`, capped at `2^30-1` | 29,732,392 | 31 | 31 |

On the smaller example the five sums of squared label counts are 9, 11, 9, 7 and 9 in increasing prime order, so the exact winner is strict. On the larger example the first Fermat midpoint misses and the 386th succeeds. Both rankings order the primes 31, 29, 23, 19, 17. The theorem concerns the expected survivor fraction over eligible integers. The size of an individual observed bucket and the cost of obtaining its reading remain separate quantities. [Reproducible comparison](../experiments/pascal_interval_stability.py)
