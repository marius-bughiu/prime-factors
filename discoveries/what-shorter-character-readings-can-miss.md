# Can a shorter character reading give the same square decision?

The numbers **33,673** and **37,001** share the same last eight binary digits. For both, the sum of the Jacobi symbols from 1 through one sixteenth of the product is exactly **72**. Yet 2 has a square root modulo 33,673 and none modulo 37,001. Extending the sum to one eighth gives 94 and 113. Their opposite parities distinguish the answers. The products were chosen to test whether shortening the interval loses information. Their factors are $151\times223$ and $163\times227$. [Lean certificates for the decisions](../PrimeFactors/ShorterJacobiPrefixCollision.lean) · [Direct sum and smoothed interval replay](../experiments/smoothed_class_number_intervals.py)

## Shortening the interval

Write $S_k(N)=\sum_{1\le j\le N/2^k}(j/N)$ for two distinct odd primes with $N=pq\equiv1\bmod8$. Every nonzero Jacobi symbol contributes one modulo two. The zeros mark exactly the multiples of $p$ or $q$ in the interval, and it ends below their product. Hence

$$
 S_k(N)\equiv\left\lfloor N/2^k\right\rfloor
 -\left\lfloor p/2^k\right\rfloor-\left\lfloor q/2^k\right\rfloor\pmod2.
$$

For $k=3$ this decides the square question for 2. For **every** $k\ge4$, fix any suffix of $e\ge k+1$ bits ending in 001. There are arbitrarily large prime pairs with that exact product suffix, the same parity of $S_k$, and the same square status of $-1$, for which the square status of $2$ differs. The general theorem concerns parity. Equality of the full signed sum is an additional property of the two small examples. [Quotient identity](../PrimeFactors/JacobiEighthParity.lean) · [Construction and prime realization](../PrimeFactors/ShorterJacobiPrefixCollision.lean)

To see why a collision is possible, take a square root $r$ of the product residue and put $h=2^{k-1}$. The factor residues $(r,r)$ and $(r+h,r+3h)$ give the same product modulo $2^{k+1}$ and the same square status for 2. Their two sums of factor quotients have opposite parities. A third choice with first residue $r+4$ switches the square status. Whichever quotient parity that third pair gives, one of the first two choices matches it. The proof lifts the other prime to preserve the entire specified product suffix. Dirichlet’s progression theorem supplies arbitrarily large primes. For **2,048-bit** products of two 1,024-bit primes the proof allows $k+1\le e\le485$, assuming the stated two-endpoint prime counts under Dirichlet GRH. [Lean realization and exact width](../PrimeFactors/ShorterJacobiPrefixCollision.lean) · [Ernvall-Hytönen and Palojärvi, Corollary 2](https://arxiv.org/abs/2003.01925)

## Looking at a list of Euler factors

For an odd prime $\ell$, the local Euler factor of the quadratic character for discriminant $dN$ depends on $(dN/\ell)$. Consider $N_1=278{,}974{,}081=16{,}417\times16{,}993$ and $N_2=481{,}126{,}801=21{,}803\times22{,}067$. Both products have 29 bits and are 1 modulo 9,240. The table gives the signs for either product. The primes of the first pair are both 1 modulo eight and the primes of the second pair are both 3. Only the first product admits a square root of 2. [Checked products and local signs](../PrimeFactors/QuadraticEulerPrefixPopulation.lean)

| Site $\ell$ | $(N/\ell)$ | $(-4N/\ell)$ | $(-8N/\ell)$ |
| ---: | ---: | ---: | ---: |
| 13 | +1 | +1 | −1 |
| 17 | +1 | +1 | +1 |
| 19 | +1 | −1 | +1 |

Pick up to $t=995$ distinct odd primes in advance, of any sizes. For each possible common prime ending $a=1,3,5,7\bmod8$, **more than $2^{1994-t}$ distinct 2,048-bit products** give $(N/\ell)=+1$ at every selected site. All products equal one modulo 9,240. Their primes have 1,024 bits and differ in size by a factor less than $13/12$. Any integer twist gives $(dN/\ell)=(d/\ell)$ on these products. Thus even the exact Euler factors of both imaginary quadratic characters, at every selected site, can agree for all four choices of ending. With 512 sites the bound is more than $2^{1482}$ products per ending. [Population theorem](../PrimeFactors/QuadraticEulerPrefixPopulation.lean) · [Prime counts in the chosen interval](../PrimeFactors/FixedWidthSquareDecisionWheel.lean)

The proof counts actual pairs without assuming different sites give independent signs. First restrict primes to one progression modulo 9,240 and remove the selected sites themselves. The published unconditional progression estimate leaves more than $2^{998}$ primes in the interval. Their vectors of signs have at most $2^t$ possible values. Two primes with the same vector have a product with a positive sign everywhere. Cauchy–Schwarz bounds the number of matches. Removing the diagonal and counting unordered pairs once yields the stated bound. Lean takes the progression estimate as an explicit premise. [Bennett, Martin, O’Bryant and Rechnitzer, Theorem 1.2](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=5) · [Counting and injectivity proof](../PrimeFactors/QuadraticEulerPrefixPopulation.lean)

The same obstruction holds when each next site and integer twist are chosen from the previous answers. Follow the hypothetical transcript in which each query returns $(d/\ell)$. Its first $t$ queries mention at most $t$ primes. Every counted product follows that entire transcript, by induction on the number of queries. This result describes a procedure supplied with the common product residue and these local readings. A procedure using other arithmetic on the full input has more information. [Adaptive transcript theorem](../PrimeFactors/QuadraticEulerPrefixPopulation.lean)

The classical smoothed class-number formula combines signs with weights that depend on the full product. It recovers the *whole* signed eighth-interval sum on a square-root scale. The finite-prefix collision and the Euler-factor collision describe two different ways of losing the relevant information. The pinned Riemann project supplies Dirichlet zero-location statements for the progression-count connection. The smoothed formula and the fixed-list population bound use separate published results. [Smoothed calculation with certified precision](rounding-a-smoothed-class-number-reading.md) · [Pinned Dirichlet statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean)
