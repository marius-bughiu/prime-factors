# Which translation exponents can carry a factor?

For **209**, the public coefficient of $X^{208}$ in $((X+t)^3+1)^{104}$ reduces to the entire polynomial $132t^{38}+198t^{95}$ modulo 209. Every preceding coefficient, including the constant term, is zero. The first nonzero coefficient gives gcd 11. Its **index** 38 already gives gcd 19, before computing the coefficient. At 1,643 the three surviving indices are 62, 155 and 248. Their coefficients are respectively 795, 212 and 159. [Direct expansions](../tests/test_cubic_hasse_public_support.py)

## Which exponents survive

Let $N=pq$ where $p=6a+5$ and $q\equiv1\pmod6$ are primes with $p<2q$. For $b$ nonzero modulo $q$, let $R(t)$ be the coefficient of $X^{N-1}$ in $((X+t)^3+b)^{(N-1)/2}$. Its coefficients modulo $N$ are nonzero at exactly

$$j=q(3s+2),\qquad 0\le s\le \min\left(a,\left\lfloor\frac{q-3-((p-1)\bmod q)}{3}\right\rfloor\right).$$

The first surviving index is **exactly $2q$**, for every permitted $b$. The reduction modulo $p$ vanishes. The reduction modulo $q$ is a nonzero constant times the $q$th power of a lower-degree polynomial. This explains the wide spacing between surviving indices, and the binomial carry gives the precise stopping point. For 1,024-bit $q$, checking consecutive exponents from zero would reach at least $2^{1024}$ before finding the first one. This describes a sequential check. Finding the support symbolically by a different method remains a separate problem. [Frobenius identity](../PrimeFactors/CubicHasseFrobenius.lean) · [First surviving exponent](../PrimeFactors/CubicHasseSupport.lean) · [Complete support theorem](../PrimeFactors/CubicHassePublicSupport.lean)

## What an index probe can tell us

There is a simpler obstruction for every input polynomial. Write $D^k G(t)=[X^k]G(X+t)$ for the Hasse derivative and reduce coefficients modulo $N$. The ordinary derivative of $D^{N-1}G$ is $N D^N G=0$. Thus the coefficient at any positive index $j$ coprime to $N$ vanishes. In particular every probe with $0<j<N$ either has a predictable zero answer or has an index whose gcd already gives a proper divisor. Changing the origin of the translation leaves the argument valid. [Coprime-index theorem](../PrimeFactors/CubicHasseSupport.lean)

Moving the extracted order down by $s$ positions gives a wider version. If $s<j<N$ and $[t^j]D^{N-1-s}G(t)$ survives, at least one of $j-s,\ldots,j$ already has a proper gcd with $N$. For $N=35$, at order 33 the coefficient at index 15 is the unit 18. The two candidate indices 14 and 15 give the factors 7 and 5. The result places no restriction on the first $s+1$ coefficients of that nearby order. It also leaves open ways to evaluate a whole translated polynomial without probing exponents individually. [Offset theorem and proper-divisor witness](../PrimeFactors/CubicHasseOffsetSupport.lean) · [Bounded replay including nonsquarefree inputs](../tests/test_cubic_hasse_public_support.py)
