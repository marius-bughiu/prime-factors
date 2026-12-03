# What one translation of the nodal cubic gives

At $N=1961$, one translation of the cubic $X^2(X+1)$ gives 37, the smaller prime, in 22 binomial updates. The exponent 22 comes from the public integer square root. Evaluating the same translation at the usual product half-index would take 980 updates. Both formulas work for every product of distinct odd primes $p<q<2p$. The existing Pascal row with a supplied common factor width still takes fewer updates on this example. [Lean proof](../PrimeFactors/CubicHasseNodalAnchor.lean) · [Bounded controls](../tests/test_cubic_hasse_nodal_anchor.py)

## The reading at the product half-index

Only the product $N$ is supplied. Put $H=\lfloor(N-1)/2\rfloor$. The reading is the coefficient of $X^{2H}$ in the $H$th power of the translated cubic. At $-1$ the cubic is $X(X-1)^2$, so the answer over the integers is exactly $(-1)^H\binom{2H}{H}$. In particular, its magnitude for odd $N$ is the middle entry of Pascal row $N-1$. [Coefficient identity](../PrimeFactors/CubicHasseNodalAnchor.lean)

Write $p=2a+1$, $q=2b+1$. Then $H=a+pb$ and $N-1=2a+p(2b)$. Lucas's congruence removes the lowest base-$p$ digit and gives

$$
\binom{N-1}{H}\equiv\binom{2a}{a}\binom{2b}{b}\pmod p.
$$

The first binomial is a unit modulo $p$ because $2a=p-1$. Under $p<q<2p$, the numerator factorial $(2b)!$ contains $p$, and both denominator factorials $b!$ stop below it. Therefore $p$ divides the reading. Interchanging $p$ and $q$ gives the same two binomials modulo $q$, and both upper indices are below $q$. This excludes $q$, even without the balance hypothesis. At the unbalanced input $N=21$, the gcd is 1. The oddness hypothesis matters too: at $N=6$ the definition gives $H=2$, and the gcd is 6. [Local divisibility proof](../PrimeFactors/CubicHasseNodalAnchor.lean) · [Mathlib's Lucas theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html)

## The first diagonal entry that can work

Use the same translation but choose any half-index $j$. Its absolute value is $\binom{2j}{j}$. When $2j<p$, neither prime divides any factorial in that row. At $j_0=(p+1)/2$ the row is $p+1$, still below $q$, and the numerator factorial contains $p$ while each denominator factorial stops before it. This proves that $j_0$ is the **first** diagonal with gcd greater than one for any distinct odd primes $p<q$. [First diagonal theorem](../PrimeFactors/CubicHasseNodalAnchor.lean)

Without knowing $p$, set $U=\lfloor\sqrt N\rfloor$ and $j=\lfloor(U+1)/2\rfloor$. The even row $2j$ is $U$ or $U+1$. It lies between $p$ and $q-1$ since $p\le U<q$ and $q$ is odd. The condition $j<p$ holds exactly when $q\le 4p-4$, so throughout that range the gcd is $p$. At the next possible odd endpoint $q=4p-3$, one gets $j=p$ and Lucas gives $\binom{2p}{p}\equiv2\pmod p$. The gcd there is 1. For example $N=85=5\cdot17$ gives $j=5$ and the signed reading is 3 modulo 85. This endpoint describes the boundary of the guarantee. Products farther out can still succeed. [Square-root range and endpoint](../PrimeFactors/CubicHasseNodalAnchor.lean)

Throughout the guaranteed range, $j!$ is coprime to $N$. The product of the integers from $j+1$ to $2j$ therefore has the same gcd as the binomial. One can reduce each multiplication modulo $N$ and skip the factorial division entirely. This is the ordinary interval product underlying the earlier short Pascal row. [Short row proof](../PrimeFactors/ShortPascalRow.lean)

The public index costs exactly $\lfloor(U-p)/2\rfloor$ extra diagonal updates beyond the first hit. Under $q<2p$, Lean proves $j^2<2j_0^2$, so the update count is less than $\sqrt2$ times the first possible count. For two 1024-bit primes even that first count exceeds $2^{1022}$. The square-root reading therefore still requires exponentially many updates in a literal multiplicative evaluation. [Overhead bounds](../PrimeFactors/CubicHasseNodalAnchor.lean)

## What it costs

A literal multiplicative evaluation of the middle binomial takes $H$ exact updates. Its exact integer has at least $H+1$ bits because $\binom{2H}{H}\ge 2^H$. At an odd 2048-bit input this lower bound alone is at least $2^{2046}+1$ bits. Computing a residue may use another representation. A step that divides a residue modulo $N$ requires an invertible denominator. [Integer size bound](../PrimeFactors/CubicHasseNodalAnchor.lean)

For 1961 the public diagonal is row 44, column 22. Its coefficient has 41 bits, its residue is 1036, and the gcd is 37. The first successful diagonal is column 19. At the product half-index the binomial has 1955 bits and residue 1480. The nodal difference table used 26 translations, 980 coefficient updates, 25,480 modular Horner updates and 325 modular differences to recover a terminal difference whose gcd is 53. The earlier square-root-index Pascal formula uses column 43 of row 1960 and gives 53 after adding one to the residue. With the common factor width supplied, the shorter Pascal formula uses column 13 of row 44 and gives 37. [Difference table](the-difference-degree-of-a-nodal-cubic.md) · [Square-root-index formula](pascal-readout.md) · [Equal-width short row](a-shorter-pascal-row-for-equal-width-primes.md)

Independent tests covered all 396 products of distinct odd primes up to 2000. They checked every diagonal through the first hit, the square-root reading on all 85 products in the guaranteed range, and all three examples at the first possible failure. The product-half reading was also checked on the 42 balanced products. [Arithmetic controls](../tests/test_cubic_hasse_nodal_anchor.py)
