# A large prime in the gap between the factors

For **more than one in 9,555** of all 2,048-bit products of two distinct 1,024-bit primes, some prime $m$ in $[3\cdot2^{510},2^{513})$ divides the gap between the factors. When it does, the right square-root class modulo $m^2$ leads directly to the correct factor midpoint. The interval contains **more than $2^{503}$ primes**. Knowing that a useful prime exists and finding it from a given product are very different costs. [Fixed-width population and midpoint proofs](../PrimeFactors/PrimeGapBandPopulation.lean)

## The population and the cost of the choice

Choose an unordered pair of distinct 1,024-bit primes uniformly from all pairs whose product has 2,048 bits. Unique factorization gives the same weight to each eligible integer. The table uses this full population, including pairs outside the smaller upper interval used in the fixed-modulus study. [Population and uniqueness](../PrimeFactors/PrimeGapBandPopulation.lean) · [Fixed-modulus study](how-often-prime-factors-share-a-remainder.md)

| Primes available to choose from | Number of primes available | Guaranteed fraction of the full population with a hit |
| --- | ---: | ---: |
| $3\cdot2^{510}\le m<2^{512}$ | Greater than $2^{499}$ | Greater than $1/68{,}445$ |
| $3\cdot2^{510}\le m<2^{513}$ | Greater than $2^{503}$ | Greater than $1/9{,}555$ |

The proof first counts primes in the factor interval and both modulus intervals using checked Chebyshev inequalities. For each modulus, two factors with the same remainder give a hit. Different auxiliary primes cannot count the same product twice. Their product would divide the positive factor gap but already exceed it. This also proves that each qualifying input has a unique successful auxiliary prime in the chosen interval. The proof needs no distribution assumption on primes in individual arithmetic progressions. [Finite counts, disjointness and transfer to the full population](../PrimeFactors/PrimeGapBandPopulation.lean)

The first-midpoint search goes back to the squared-modulus variant of Fermat's method. If $N=pq$, put $h=(p+q)/2$ and $d=(q-p)/2$. On a hit, the odd prime $m$ divides $d$, so $h^2=N+d^2$ implies $h^2\equiv N\pmod{m^2}$. Here $h-\lceil\sqrt N\rceil<m^2$. The true midpoint is therefore the first entry at or above the anchor in its class. The finite count above gives an explicit lower bound at the actual bit size for a method already studied asymptotically. [Checked midpoint criterion](../PrimeFactors/GapStride.lean) · [Asymptotic prime-band analysis and prior work](gap-search-frequency.md)

## What a shorter list can cover

For **every** predetermined subset of at most $2^{80}$ primes from either interval, fewer than one in $2^{416}$ eligible products has a hit in that subset. This includes an ideal procedure that knows which member to pick whenever its list contains a successful prime. The full-band count gives no way to nominate that prime cheaply. [Fixed-list limit for the full population](../PrimeFactors/PrimeGapBandPopulation.lean)

There is a separate limit for the squarefree sum lift on the upper prime sample. A list of at most $2^{40}$ moduli, each at least $2^{510}$, yields a complete match on fewer than one in $2^{457}$ pairs. Even a *partial* gain of at least $2^{480}$ from any of $2^{40}$ squarefree moduli at most $2^{511}$ can occur on fewer than one in $2^{396}$ pairs. The choice within either list may depend on the whole product. For the partial bound, any gain $g$ divides both the modulus and the gap, and $m/g$ is at most $2^{31}$. This covers all candidate gains with the stated size, including gains that omit prime factors of a composite modulus. [Finite menus and proper-divisor gains](../PrimeFactors/PrimeGapMenuLimit.lean)
