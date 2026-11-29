# Can the other terms also be products of two large primes?

Yes, even if we require them to share neither prime with the input. For any balanced 2,048-bit semiprime and any twelve periods through $2^{40}$, at least $2^{1052}$ other products of two distinct 1,024-bit primes enter every grid with exactly the target's coefficients. This count uses explicit prime-count estimates under the generalized Riemann hypothesis for Dirichlet L-functions. Lean checks the finite deduction from four endpoint inequalities. [Lean theorem](../PrimeFactors/PrimePairWheelCollision.lean) · [Published estimates, Corollary 2](https://arxiv.org/pdf/2003.01925#page=2)

The distinction matters here because some previous witnesses had a known small divisor. One might try to remove them by recognizing more small factors. The new witnesses have no prime divisor below $2^{1023}$. The theorem counts other terms that the measurements mix together. A factoring algorithm still has access to all the digits of the original input and can use other arithmetic relations.

## Choosing the two intervals from the product

Let $H=\lfloor\sqrt N\rfloor$ and $W=2^{1017}$. Choose $r$ from $(H-4W,H-3W]$ and $s$ from $(H-2W,H-W]$. The intervals are disjoint, inside the 1,024-bit range, and every product satisfies $4N/5<rs<N$. Through degree $4N$, each product therefore has exactly four multiples. For a residual coprime to six their divisor-sum coefficients are $1,3,4,7$. [Interval and column geometry](../PrimeFactors/PrimePairWheelCollision.lean) · [Four-multiple identity](../PrimeFactors/WheelCoreCollision.lean)

Take $m$ to be the product of the twelve or fewer periods, using six instead when this product is one or two. Every period divides $m$ and $3\le m\le2^{480}$. Choose $r\equiv1\pmod m$ and $s\equiv N\pmod m$. Both classes are coprime to $m$ because the input's prime factors exceed $m$. The product $rs$ and each of its four multiples then have the corresponding target residues at every selected period. The bands and residues can all be specified before either factor of the input is known. [Modulus and reduced-residue proofs](../PrimeFactors/PrimePairWheelCollision.lean)

For each interval, the published prime-count estimate and the repository's bounds on the logarithmic integral give a count of at least

$$
\frac{2^{1017}}{710\,\varphi(m)}-26400\,2^{512} > 2^{526}+2.
$$

Even after removing both input primes there are at least $2^{526}$ choices on each side. Unique prime factorization and the disjoint intervals make all $2^{1052}$ resulting products distinct. The pinned RH repository states the Dirichlet zero-location condition. The bridge from that condition to numerical counts is the external result of Ernvall-Hytönen and Palojärvi. The endpoint estimates remain explicit hypotheses of the local Lean proof. [Analytic input in Lean](../PrimeFactors/WideResiduePrimeSupply.lean) · [Corollary 2](https://arxiv.org/pdf/2003.01925#page=2) · [Pinned Dirichlet statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean)

## A finite example with all primes checked

For $N=4,207,078,963=64,853\times64,871$, use $H=64,861$, $W=512$ and period 13. The first interval contains exactly four primes congruent to 1. They are 62,869, 62,921, 63,103 and 63,311. The second contains exactly three primes congruent to $N\bmod13=9$. They are 63,839, 64,151 and 64,333. All twelve products have the same four bin positions as $N$, and none shares a prime with it. This selected example can be checked directly without an analytic hypothesis. [Complete finite calculation](../PrimeFactors/PrimePairWheelExample.lean)
