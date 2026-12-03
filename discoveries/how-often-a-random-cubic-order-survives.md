# How often a random smooth cubic gives a usable order

At $91=7\cdot13$, there are 6,552 smooth pairs of coefficients $(a,b)$ modulo 91 for the cubic $X^3+aX+b$. We computed the translated readings directly from 91 for **every** such pair. The gcd across the readings identified a prime on **1,296** curves. The gcd of the last nonzero forward difference identified a prime on **6,480** curves, using those same readings. The remaining 72 curves gave zero throughout. The test for a square at $24N+1$ also fails at 91, so the improvement comes entirely from the differences. [Exhaustive composite-index replay](../tests/test_cubic_hasse_random_peak.py)

The two measurements succeed in different circumstances. For the gcd across the readings to reveal a factor, every reading must vanish at one prime and some reading must survive at the other. The difference table can also distinguish curves that survive at both primes. When the two local degrees differ, the last nonzero difference vanishes at exactly one prime. Equal finite degrees imply $24N+1$ is a square, which gives a separate factor test using the product. A finite order also supplies three candidates directly. [Degree and square proofs](../PrimeFactors/CubicHasseDegreeGapMeasurement.lean)

At 5,429 both prime factors are 1 modulo 4. Every smooth Legendre curve misses the earlier test based on a single vanishing invariant. Take the Legendre parameter 2, which translates to $X^3-X$. The 43 values starting at zero have joint gcd 1. Their 32nd difference is 2,848, with gcd **89**. [Legendre family proof](can-a-one-parameter-curve-family-make-hasse-zeros-common.md) · [Public calculation](../tests/test_cubic_hasse_random_peak.py)

## Exact fraction for a given input

Fix distinct primes $3<p<q<2p$. Draw the pair $(a,b)$ uniformly among the pairs smooth at both primes. Let $s_p$ be the number of supersingular labels in $\mathbb F_p$ and define $s_q$ in the same way. Good coefficient pairs give equal weight to each label, and the two prime-field draws are independent by CRT. A smooth curve has an all-zero word exactly when its own Hasse invariant vanishes at *both* primes, because the partner translation polynomial survives in each field. Consequently the proportion with no finite order is exactly

$$ \frac{s_p s_q}{pq}. $$

For the additional example $1,829=31\cdot59$, independent enumeration gives $s_{31}=3$ and $s_{59}=6$. The exact fraction with a usable order is $1-18/1829$. This count conditions on smoothness and weights the coefficient pairs themselves. [Count and nonvanishing proof](../PrimeFactors/CubicHasseRandomPeak.lean) · [Uniform sampling model](how-often-a-random-short-curve-separates-two-primes.md)

## At 2,048 bits

With two 1,024-bit primes and a 2,048-bit product, the all-zero probability is **below $2^{-1008}$**. The previously stated prime-field estimate gives $s_p/p<210/\sqrt p$ under the published Deuring counts, class-number formula and explicit quadratic $L(1,\chi)$ bound. Multiplication gives $44,100/\sqrt{N}$, which is below $2^{-1008}$ since $44,100^2<2^{31}$ and $N\ge2^{2047}$. These analytic inputs are named premises in Lean. The finite counts and the degree decoder have no analytic hypotheses. [Lean estimate](../PrimeFactors/CubicHasseRandomPeak.lean) · [Published inputs and constants](how-often-a-random-short-curve-separates-two-primes.md)

This changes how much information we can recover from a table we already have. The direct full-width calculation still asks for more than $2^{1022}$ translated values before the order is known. The finite probability describes which tables contain a signal. It gives no corresponding bound on the time needed to acquire one. [Public measurement window](which-primes-divide-every-translated-cubic-reading.md)
