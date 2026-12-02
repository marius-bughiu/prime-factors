# When two odd-grid words differ at nearly half the sites

For two pairs of unit endings (a,b) and (c,e) at an odd prime ℓ, the proportion of differing half-grid readings lies **strictly between 40% and 60%** under an explicit condition. Assume ℓ>256 and that no four signed odd integers i,j,k,m, all of absolute value at most 2,187, satisfy ia+jb+kc+me ≡ 0 modulo ℓ. For example, the equal-product pairs (1,8) and (2,4) satisfy the condition at every prime above 32,805. The combination i+8j+2k+4m is odd, and its absolute value is then less than ℓ. [Near-half count and example](../PrimeFactors/OddGridNearHalf.lean) · [Exact relation condition](../PrimeFactors/OddGridHarmonics.lean)

At width 65,537, four chosen primes give the products 917,519 × 983,063 and 4,915,277 × 4,915,279. Their public remainder modulo 131,074 is 65,545 in both cases. Their ordered remainders modulo 65,537 are (1,8) and (2,4). Lean verifies the primes and the short-relation condition. An independent count using the exact floor identity finds disagreements at 16,384 of the 32,768 sites. [Checked prime control and measured equivalence](../PrimeFactors/OddGridSampleRecovery.lean) · [Independent count](../tests/test_odd_prefix_distance.py)

The measurement compares the two parity columns at each of the (ℓ−1)/2 sites. For products of two distinct odd primes coprime to ℓ with the same public residue modulo 2ℓ, these differences equal the differences between the actual inclusive Jacobi-prefix parities. The condition above depends on both candidate pairs. It does not supply their endings from the public product. [Jacobi comparison](../PrimeFactors/OddPrefixLinearDistance.lean) · [Distance bound for all fixed-product pairs](how-many-odd-grid-readings-can-be-missing.md)

## Why the distance approaches half

The signs of four real sine waves tell whether each pair of readings agrees or disagrees. Approximate each sign by starting at x=sin(2πta/ℓ) and repeatedly replacing x by (3x−x³)/2. This operation preserves the sign and keeps the magnitude at most one. After n iterations the error in magnitude is at most (1−x²)^(2ⁿ). The resulting wave is a linear combination of odd harmonics of order at most 3ⁿ. When their signed frequencies cannot sum to zero, character orthogonality makes the complete sum of the four approximations exactly zero. [Cubic and frequency proofs](../PrimeFactors/OddGridCubicSmooth.lean)

Put M=2ⁿ and assume 2M<ℓ. For any unit ending, the complete mean of (1−x²)ᴹ is exactly binom(2M,M)/4ᴹ. In the expansion of the even cosine power, only its middle term has frequency zero. Removing the zero site before counting leaves the following finite estimate. If D is the number of differing half-grid sites, then

$$
\left|\frac{D}{(\ell-1)/2}-\frac12\right|
\leq \frac{2\binom{2M}{M}}{4^M}.
$$

Seven cubic iterations give M=128 and a right side below 0.1. Nine iterations give M=512 and a right side below 0.05, with the largest odd harmonic increasing to 19,683. The proved inequality is valid at every eligible finite modulus. [Exact cosine moment](../PrimeFactors/OddGridCosineMoment.lean) · [Relative distance and seven-iteration bound](../PrimeFactors/OddGridNearHalf.lean)

The error shrinks at least as fast as 2/√(3M+1). The successive ratio of the central binomial coefficients normalized by 4ᴹ is (2M+1)/(2M+2). Squaring and multiplying by 3M+1 gives an induction whose polynomial remainder is exactly M. [Elementary tolerance bound](../PrimeFactors/OddGridCentralTolerance.lean)

At a fixed true pair and public product N=ab, each possible first ending c fixes its partner N/c. For a given short coefficient tuple the relation becomes kc²+(ia+jb)c+mN=0. When ℓ exceeds the harmonic cutoff R, k is nonzero modulo ℓ and this quadratic permits at most two values of c. Therefore at most 2(R+1)⁴ ordered first endings can violate the condition. At R=2,187 this bound is 45,837,325,148,672, so on smaller grids checking an individual pair can be much more informative than the population bound. [Quadratic exception count](../PrimeFactors/OddGridHarmonicExceptions.lean)

For every fixed true pair and every prime 2,187<ℓ≤2¹⁰²⁴, at most one in 2²⁴ ordered samples of 1,536 independent uniform half-grid sites leaves an inequivalent fixed-product ending pair tied on every supplied bit. This finite count uses the 40% distance for pairs satisfying the short-relation condition and the unconditional 1/32 bound for the limited exceptional set. Repeated sites are allowed. A direct scan for a high-index site still visits a prefix whose length is proportional to the product. [Exact sampling count](../PrimeFactors/OddGridSampleRecovery.lean) · [Full-grid cost and erasure guarantees](how-many-odd-grid-readings-can-be-missing.md)
