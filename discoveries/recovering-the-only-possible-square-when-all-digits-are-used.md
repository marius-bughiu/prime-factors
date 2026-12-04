# Recovering the only possible square when all digits are used

If two groups use every signed digit of $N=pq$, their square test has at most one successful unordered pair of values. For distinct primes $5\le p<q$, the positive group must equal $((p+q)/2)^2$ and the negative group must equal $-((q-p)/2)^2$. This gives a way to skip many guesses using the product alone. It also rules out this particular route for all but a small fraction of balanced inputs. [Characterization and population corollary](../PrimeFactors/SignedBandFermat.lean)

## Why the values are forced

Let $S>0>T$ be the two group sums. Their signs must differ because the remaining digits sum to zero and the discriminant is $-4ST$. If this is $w^2$ with $w>0$, then

$$(S-T-w)(S-T+w)=(S+T)^2=N^2.$$

Both factors on the left are positive. Their sum is less than $4N$ by the signed-digit magnitude bound. Each therefore lies strictly between $N/4$ and $4N$. The divisors of $p^2q^2$ in that interval can only be $p^2,pq,q^2$ for primes $5\le p<q$. The two brackets are distinct and their product is $N^2$, so they must be $p^2$ and $q^2$. Adding the brackets and using $S+T=N$ yields the two required squares. Conversely, if those two squares are the observed groups, the discriminant is an exact square. [Proof](../PrimeFactors/SignedBandFermat.lean)

## Locating the squares from the public digits

Let $P$ be the sum of the positive signed powers and $M$ the sum of the absolute values of the negative ones. Their difference is the public input. Start by assigning each digit according to its sign. Moving a selected collection of digits to the opposite group reduces *both* candidate square magnitudes by the same number $E$, the sum of the unsigned powers moved. Thus $E$ uses only occupied bit positions of $P+M$, and the target is exactly

$$0\le E<M,\qquad P-E=a^2,\qquad M-E=g^2.$$

The corresponding factors are $a-g$ and $a+g$. Start the search with the cap $M-1$. Round it down to the largest integer using only occupied positions. Round down again to the largest integer for which subtracting it from $P$ gives a square, then do the same for $M$. No step crosses a possible solution. A fixed point satisfies all three conditions. A pass that fails to find a fixed point decreases the cap or proves no solution remains. The implementation reuses a square established by the previous step. [Bit and square projections](../PrimeFactors/SignedBandFermatSearch.lean) · [Search implementation](../experiments/signed_band_fermat.py)

For $9{,}875{,}401$, the public digits give $P=10{,}485{,}769$ and $M=610{,}368$. The search finds $E=20{,}544$ in 12 passes and 24 integer square roots. The remaining squares are $3{,}235^2$ and $768^2$, giving $2{,}467$ and $4{,}003$. Testing every admissible correction takes 124 discriminants here. Ordinary Fermat search takes 93 consecutive midpoints. We chose this example for having the largest Fermat count among the successes in the following census. [Reproducible census](../experiments/signed_band_fermat.py)

## Coverage and cost

The census includes all 27,549 pairs of distinct primes at least five with equal widths from three to twelve bits and a product of twice that width. Exactly 411 admitted the partition. Using the digits' signs directly found 22 of them. Allowing one sign reassignment found 112. A cut separating a low prefix from a high suffix found 237. Checking for a square group with only one or two signed digits found 242. The union of these short searches found 347 distinct products. Ordinary Fermat search already split 293 of the 411 at its first midpoint.

| Search | All 27,549 inputs | The 411 inputs admitting a partition |
| --- | ---: | ---: |
| Exhaustive admissible corrections | 4,834,776 discriminants | 60,809 discriminants |
| Decreasing-cap search | 399,076 integer square roots | 1,225 integer square roots |
| Consecutive Fermat search | 680,664 midpoints | 1,725 midpoints |

Fermat recovered factors on all 27,549 inputs. On the other 27,138, the decreasing-cap search certified absence of this digit partition. The counts measure different operations. Neither the favorable example nor the small-width census establishes a general speedup. [Experiment](../experiments/signed_band_fermat.py)

At full width, fewer than one in $2^{299}$ uniformly sampled eligible pairs admits *any* successful partition with zero remainder. Both groups can use as many positions as the input allows. The proof encodes two disjoint nonadjacent signed words across the low 1,024 positions. Their count satisfies a recurrence with one option for an empty position and four for an occupied position followed by a gap. It bounds possible square roots separately when either the midpoint or the half-gap is divisible by $2^{328}$. This result concerns zero remainder. With a nonempty remainder there are other successful pairs. [Full-width count](../PrimeFactors/SignedBandFermatPopulation.lean) · [Example with a nonempty remainder](when-a-square-from-two-digit-bands-certifies-a-factor.md)
