# Does the exact cancellation at 437 survive at full size?

It cannot. At 437, two selected bins have equal off-target divisor sums of 83,496 after removing the recognized terms. The same fixed pair at any 2,048-bit product of two distinct primes above three has a positive difference greater than $(4N)^2/512$. This statement concerns the **actual** divisor sums. It allows all the positive and negative terms to cancel as much as their arithmetic values permit. [Exact computation at 437](../PrimeFactors/ActualWheelExample.lean) · [Full-size theorem](../PrimeFactors/ActualWheelNuisance.lean) · [How the small example was selected](when-uncancelled-divisor-terms-sum-to-zero.md)

## What we measured

Through degree $D=4N$, add terms with remainder 6 modulo 13 and subtract terms with remainder 7 modulo 12. Remove degrees whose remaining part after stripping powers of 2 and 3 is 1 or prime, and account separately for the four multiples of $N$. Call the true signed sum of the other divisor contributions $R$. The public offsets in the Fourier coefficient $\sigma(d)-d-1$ cancel out of this accounting because $d+1$ is known exactly. [Exact bin partition](../PrimeFactors/ActualWheelNuisance.lean)

For products congruent to 437 modulo 156, only $4N$ enters the positive bin, with coefficient $\sigma(4)=7$. None of the four target multiples enters the negative bin. Assuming $R=0$ gives the right prime sum at 437. On any full-size target with those same residues the resulting sum error $R/7$ exceeds $2^{4086}$. The two-bin rule was discovered by comparing actual divisor sums at 437. [Target weights and normalized error](../PrimeFactors/ActualWheelNuisance.lean)

## Why the sign becomes certain

First include *every* divisor sum in each bin and write its mass as $F_{m,r}(D)$. For each complementary divisor $v$ of a degree $d=uv$, the other divisor $u$ lies in a single progression when $r$ is a unit and $v$ is coprime to $m$. Grouping the terms by $v$ shows that different moduli can have different leading masses, even when the number of terms in their bins looks similar. The first 256 groups, with a proved upper bound for the tail, give $F_{13,6}(D)-F_{12,7}(D)>D^2/96$ at the required size. The calculation uses exact rational bounds on the two truncated leading coefficients. [Progression sums and explicit errors](../PrimeFactors/DivisorMassProgression.lean)

Next bound how much the removals can change this gap. Across **all** residues the total divisor mass of degrees with remaining part 1 or prime is less than $D^2/128$ for $D\ge2^{2049}$. The proof splits off the powers of 2 and 3 and bounds large primes using the elementary inequality for the product of primes up to a given cutoff. The four target multiples contribute exactly $15\sigma(N)$ in total, at most $60N$ for the semiprimes considered here. Subtracting both allowances leaves more than $D^2/512$. Every inequality in this full-size sign argument is unconditional. [Known-term bound](../PrimeFactors/WheelKnownDivisorMass.lean) · [Four target terms and subtraction](../PrimeFactors/ActualWheelNuisance.lean)

## A separate small-input check

All 903 unordered pairs of distinct nine-bit primes were checked with the two bins fixed in advance. On 429 products the target weight was nonzero. All 429 residual differences were positive. On the 20 products congruent to 437 modulo 156, the smallest residual was 1,161,764,342. A shared divisor-sum sieve supplied the actual values, including those at the target products, solely to check this prediction. The proof at full size does not extrapolate from this census. [Complete small-group results and work](../benchmarks/divisor-bin-bias.json)
