# Why a square in one product also splits its sign-flipped companion

A choice of remainder can exclude many digit assignments at once. Let $S,T$ be two disjoint nonzero groups in the canonical signed binary word of $N$. Put $R=N-S-T$ and $M=|N-2R|$. Reverse the sign of every digit in $R$ and take the absolute value. The new word represents $M$ and has exactly the same occupied bits as $N$. If the square test passes for $N\ge6$, it splits **both** $N$ and $M$. Consequently, a prime $M$ rules out every way of dividing the other digits into $S$ and $T$. [Symmetry and proof](../PrimeFactors/SignedBandCompanion.lean)

## One square, two factorizations

Before taking the absolute value the flipped word is $S+T-R$. Its remainder is $-R$, so its discriminant is still $R^2-4ST$. If the word is negative, reversing all its signs restores a positive input and again preserves the discriminant. Nonadjacency survives both operations. Applying the same transformation twice returns $N$. The signed-digit magnitude bound also gives $N/2<M<2N$ for positive $N$. These facts allow the universal square certificate to apply on both sides. The empty remainder gives back the original input. [Universal square certificate](when-a-square-from-two-digit-bands-certifies-a-factor.md)

At $N=205$, take $S=1$, $T=252=256-4$ and $R=-48=16-64$. The flipped number is $301$. The same square $36^2$ yields the two gcds 5 and 41 on 205, and 43 and 7 on 301. These two inputs have no factor in common. [Checked example](../PrimeFactors/SignedBandCompanion.lean) · [Independent replay](../experiments/signed_band_companion.py)

## What can be ruled out before guessing either group?

For $N=pq$ with primes $5\le p<q$, a passing square forces the companion $M$ to have a factorization $M=ab$ with

$$q/8<a<4q,\qquad p/8<b<4p.$$

Indeed, $(S-T-w)(S-T+w)=N(N-2R)$ at an exact square $w^2$. Both bracket magnitudes are below $4N$. Neither bracket can absorb all of $N$ because that would force three to divide $N$. The primes $p,q$ therefore divide separate brackets. Removing them leaves the two stated companion factors. If $q<2p$, every prime divisor $\ell$ of $M$ must satisfy $\ell^2<32N$. A known prime divisor violating this inequality excludes the remainder using only public arithmetic and the stated balance promise. [Divisor window and whole-remainder exclusions](../PrimeFactors/SignedBandCompanionDivisors.lean)

We tested all 362 pairs of distinct primes at common widths five through eight bits, including products of either possible width. There were 406 unordered square hits on 192 inputs. Testing only whether $M$ is prime cut discriminant roots from 183,664 to 150,727, at the cost of 15,362 primality tests. Stripping prime factors through 13 and then checking the remaining cofactor cut discriminant roots to 101,110. This cost 15,362 screening gcds, 12,594 additional square roots for primality, 724 square roots to set up intervals and 446,618 trial remainders for primality. All 406 hits survived. Every excluded companion's small divisors were independently enumerated for validation.

On the test machine the direct digit search took 0.077 CPU seconds and full cofactor screening took 0.121 seconds, medians of three runs. Limiting the expensive checks to groups with at least 31 possible partitions gave 0.082 seconds. Plain trial division of the original small inputs needed just 24,839 remainders, 362 square roots and 362 divisions to recover cofactors. These timings describe small inputs and distinguish savings in square roots from the cost of establishing a companion's factor structure. [Experiment and complete operation counts](../experiments/signed_band_companion.py)

## Arbitrary positions with a budget on selected digits

A separate full-width bound allows every position in the product and every remaining digit. If the two selected groups use at most $K$ occupied positions in total, their integer values with exactly $j$ selected digits have at most $\binom{2050-j}{j}4^j$ possibilities. The binomial coefficient counts nonadjacent positions among 2,049 sites. Each has two choices of sign and two choices of group. Each fixed nonzero pair of values admits at most the divisor count of $|ST|$ positive inputs with a square. Thus fewer than one in $2^{657}$ eligible products can pass with $K=128$. The bounds are fewer than one in $2^{163}$ at $K=224$ and one in $2^{19}$ at $K=256$. The position and group assignments may depend on the input. [Unrestricted-position count](../PrimeFactors/SignedBandWeightPopulation.lean) · [Fixed-value divisor bound](../PrimeFactors/SignedBandDivisorBound.lean)
