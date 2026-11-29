# When can two readings cancel the same unknown divisor sums?

For two distinct primes with product $N=pq$, the sum of the proper divisors other than 1 is $p+q$. Knowing that sum determines both primes by the quadratic formula. At $N=323$ we can recover it from 61 rounded real readings of a polynomial constructed from the product. A search using one residue class needs 83 readings under the same rules. Computing the measurements still costs more than finding 17 by trial division. [Lean factor recovery](../PrimeFactors/CoupledDivisorBin.lean) · [Reproducible measurements](../benchmarks/coupled-divisor-bins.json)

## What cancels at 323

Write $c_v=\sigma(v)-v-1$ for $v\ge2$, where $\sigma$ sums the positive divisors. Group degrees $2\le v\le4N$ by their remainder modulo $M$, and call the sum in residue $r$ the bin $A_r$. Finite Fourier averaging can read each such sum. In selecting bins, remove all powers of two and three from each degree. The remaining part has a known divisor sum if it is 1 or prime. Keep a separate unknown for every other remaining part, including $N$. The search knows the product and the promise of two distinct primes larger than three. [Finite Fourier bin identity](../PrimeFactors/DivisorGridControls.lean) · [Divisor-sum multiplicativity](https://dlmf.nist.gov/27.3)

At period 120, put $U=\sigma(143)+\sigma(203)$. The two bin identities are

$$
A_{18}=3286+12U,\qquad A_{92}=1071+7U+7\sigma(323).
$$

The combination $12A_{92}-7A_{18}=17066+84c_{323}$ removes $U$ whatever its value. The measured result gives $c_{323}=36$. The discriminant $36^2-4\cdot323=4$ then gives $(36-2)/2=17$ and $(36+2)/2=19$. At 221 a different pair cancels $\sigma(407)$ and gives the sum 30. [Checked identities for both products](../PrimeFactors/CoupledDivisorBin.lean)

## What the search and measurements cost

| Product | First one-bin period | First two-bin period | Real readings, one → two | Direct remainder tests |
| ---: | ---: | ---: | ---: | ---: |
| 35 | 9 | 18 | 5 → 10 | 1 |
| 221 | 95 | 70 | 48 → 36 | 4 |
| 323 | 165 | 120 | 83 → 61 | 5 |

These are selected examples, including a case where the count doubles. A two-bin candidate must cancel a nonempty set of unknowns and retain the target. The minima are exhaustive under these rules. To find candidates, divide each bin's off-target coefficients by their common gcd and group equal vectors. Only proportional vectors can cancel with nonzero weights. A candidate must also include one of the at most four bins containing a multiple of $N$. For 323 this leaves one pair to examine out of 287,980 possible pairs through period 120. Forming the groups still takes 154,920 degree classifications and 58,244 coefficient divisions to normalize the vectors. Independent determinant tests check every earlier period. [Search and accounting](../experiments/coupled_divisor_bins.py) · [Independent tests](../tests/test_coupled_divisor_bins.py)

The 61-reading count assumes direct access to one specified real projection at each conjugate pair of nodes. Digitally computing those readings from scratch at 323 visited 6,878 ordered products, including products equal to 323, followed by 7,320 cosine-weighted additions. Acquiring the complex field first takes 120 independent real components. The target's primality and divisor sum are never queried when choosing the bins. Off-target residual primality checks, including their trial divisions, are charged in the receipt. [Exact counts and rational error enclosures](../benchmarks/coupled-divisor-bins.json)

## How far a reading can be off

For the fixed projection at 323, an error of at most four per reading puts the factor-sum error below $4\cdot19/84<1$. There is only one even integer in that distance of the estimate. If each node instead measures a unit-length projection aligned with its local weight, error six suffices. The mean squared magnitude of the complex weights is exactly 193, so the factor-sum error is at most $6\sqrt{193}/84<1$. The same bound applies to raw complex samples with error six in complex norm. The digital replay above uses the fixed projection. [Fixed projection](../PrimeFactors/CoupledDivisorBin.lean) · [Node-dependent precision proof](../PrimeFactors/CoupledProjectionPrecision.lean)

There is also a sharp limit when each *bin sum* is measured with separate bounded error. After rescaling, bins with proportional unknown coefficients look like $y_i=t_i S+T+e_i$, where $S$ is the desired sum and $T$ is a common unknown offset. For unrestricted real $S,T$ and positive error bounds, some pair of bins achieves the best worst-case error of any estimator using all the readings. One proves the lower bound by constructing two possible signals and offsets that produce the same data. At 323, unit error on each of the two bin sums gives the sharp bound $19/84$ in this model. The factor sum in the number-theory application is restricted to even integers, and the Fourier measurements can have correlated errors. [Minimax theorem and its hypotheses](../PrimeFactors/SharedOffsetPrecision.lean)

## What happens at 2,048 bits

Take any 2,048-bit product coprime to six. In the interval $4N/5<x<N$, the multiples of $x$ that reach the cutoff $4N$ are exactly $x,2x,3x,4x$. For $x$ coprime to six the unknown $\sigma(x)$ therefore has coefficients $1,3,4,7$ at those four degrees. If $x$ has the same residue as $N$, all four contributions land in exactly the target's bins. Every choice of bin weights gives both unknowns the same coefficient. [Column and multiplicativity proofs](../PrimeFactors/WheelCoreCollision.lean)

For a single period up to $2^{40}$, Lean explicitly constructs at least $2^{1958}$ distinct composite residuals with this property. Even for **fifty** such periods chosen together there are at least $2^{31}$ residuals matching the target in every grid. To see why, take the least common multiple $L$ of the periods and six. Choose a small prime $a$ coprime to $L$. The congruences $x\equiv N\pmod L$ and $x\equiv0\pmod a$ specify one arithmetic progression. The top fifth of the interval is long enough to contain the stated number of terms, each larger than $a$ and therefore composite. [Single-period construction](../PrimeFactors/WheelCoreCollision.lean) · [Fifty-period construction](../PrimeFactors/SimultaneousWheelCoreCollision.lean)

This rules out isolating the target by linear cancellation under the stated rules for recognizing divisor sums, even if the periods were selected using the product. The witnesses in the construction have an explicit divisor. A method using that divisor, stronger arithmetic relations between residuals, or a different degree cutoff would require a separate analysis. The count concerns colliding terms; it gives no lower bound on the runtime of factoring in general.
