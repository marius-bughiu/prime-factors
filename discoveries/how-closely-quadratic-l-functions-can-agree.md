# How closely can the complete quadratic L-functions agree?

The local Euler factors of two fields can agree at many primes. Here even the **complete complex functions** for the two imaginary quadratic discriminants $-4N$ and $-8N$ can be uniformly close to the same pair of reference functions. For each possible common ending $1,3,5,7$ of the unknown primes modulo eight, more than $2^{1030}$ balanced 2,048-bit products satisfy the comparison. Everywhere with $\operatorname{Re}s\ge8$, the absolute error is **less than $2^{-85}$ per function**, at every imaginary height. On two of these four families 2 has a square root modulo the product. On the other two it has none. [Uniform bound for the actual series](../PrimeFactors/QuadraticLSeriesPrecision.lean) · [Population and square decisions](../PrimeFactors/QuadraticEulerPrefixPopulation.lean)

The model of observation matters. Suppose each requested value may have an unknown complex error with magnitude at most $2^{-85}$. Returning the two reference functions is then consistent with every product in these families, even for an unlimited number of requests in the displayed half-plane. This reasoning concerns absolute error. Particular rounding boundaries or more precise values can reveal differences. The product itself and the values near $s=1$ also contain information outside the model.

## Why a whole function can be close

For the two branches let $c_{N,4}(n)=(n/N)\chi_{-4}(n)$ and $c_{N,8}(n)=(n/N)\chi_{-8}(n)$, where the fixed twist vanishes on even $n$. The reference takes $N=1$. Lean constructs the two Dirichlet characters at the common level $8N$ and identifies their Mathlib L-functions with the displayed series wherever the real part exceeds one. In the absolutely convergent region the function is the Dirichlet series $\sum_{n\ge1}c(n)n^{-s}$. Choose the products whose symbol is positive at every odd prime through $B$. Multiplicativity gives $(N/n)=1$ at every odd $n\le B$. Since $N\equiv1\pmod4$, quadratic reciprocity gives $(n/N)=1$ there as well. Thus every coefficient through $B$ agrees with the reference, simultaneously for both fields. [Coefficient proof and finite-sum norm bound](../PrimeFactors/QuadraticLSeriesPrecision.lean) · [Mathlib's Dirichlet series](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/Basic.html)

For complex coefficient sequences $f,g$ of magnitude at most one which agree through $B\ge1$, and positive integer $k$ with $\operatorname{Re}s\ge k+1$, Lean proves

$$
 |L_f(s)-L_g(s)|\le \frac{2}{k B^k}.
$$

Indeed, for $n>B$ the magnitude of the difference of the two terms is at most $2/n^{k+1}$. Multiplying the elementary inequality $k/(x+1)^{k+1}\le1/x^k-1/(x+1)^k$ by $2/k$ bounds the whole tail by a telescoping series. This proof applies on the entire vertical half-plane because $|n^{-s}|=n^{-\operatorname{Re}s}$. [Telescoping comparison](../PrimeFactors/QuadraticLSeriesPrecision.lean)

With $B=4096$ there are at most 964 sites to supply. Apart from the primes dividing 210, each lies in one of 48 invertible residues in one of 20 blocks modulo 210. This loose bound is enough. The prime population theorem supplies more than $2^{1994-964}$ distinct products per ending. The count assumes the published unconditional modulus-9,240 progression estimate. The comparison of the Dirichlet series itself requires only the coefficient bounds and agreement. With $k=7$ the error bound is $2/(7\cdot4096^7)<2^{-85}$. With $k=15$ and $63$ the same products give errors below $2^{-182}$ and $2^{-760}$ respectively. [Prime count premise](what-shorter-character-readings-can-miss.md) · [Uniform precision theorem](../PrimeFactors/QuadraticLSeriesPrecision.lean)

## Small measurements

Consider the two 29-bit products $N_1=278{,}974{,}081$ and $N_2=481{,}126{,}801$ used in the local-character comparison. Their quadratic signs match through 19, and differ at 23. The table encloses $L(s,\chi_{dN_1})-L(s,\chi_{dN_2})$ for each twist $d$. A rational sum through 256 and an absolute tail bound $2/((s-1)256^{s-1})$ give outward-rounded endpoints. The intervals exclude zero, so the exact values distinguish this particular pair at both arguments. [Rational replay](../experiments/quadratic_lseries_precision.py) · [Enclosures and chosen inputs](../benchmarks/quadratic-lseries-precision.json)

| $s$ | Twist $d$ | Interval for the difference |
| ---: | ---: | ---: |
| 8 | −4 | $[2380557,2380559]\cdot10^{-17}$ |
| 8 | −8 | $[2275279,2275280]\cdot10^{-17}$ |
| 16 | −4 | $[3235410,3235411]\cdot10^{-28}$ |
| 16 | −8 | $[3232179,3232180]\cdot10^{-28}$ |

The numerical comparison takes place where the series converges absolutely. Moving towards $s=1$ changes the precision problem. The smoothed class-number result exploits the functional equation there. The pinned Riemann project concerns zero location, which is a separate property of these functions. [First-eighth reading at $s=1$](rounding-a-smoothed-class-number-reading.md) · [Pinned theorem statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean)
