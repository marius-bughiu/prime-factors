# Which primes divide every translated cubic reading?

For an odd product $N=pq$ and an integer cubic $f$, let $R(c)$ be the coefficient of $X^{N-1}$ in $f(X+c)^{(N-1)/2}$. Among the primes dividing $N$, **a prime divides every integer value $R(c)$ exactly when its own local Hasse invariant vanishes**. This assumes distinct primes within a factor of two and smooth cubic reductions at both. The same primes divide every integer coefficient of $R$ as a polynomial in $c$. [Exact content theorem](../PrimeFactors/CubicHasseContent.lean)

| Reduction at $p$ | Reduction at $q$ | Gcd of $N$ and the readings |
| --- | --- | ---: |
| Ordinary | Ordinary | $1$ |
| Supersingular | Ordinary | $p$ |
| Ordinary | Supersingular | $q$ |
| Supersingular | Supersingular | $N$ |

The local test at an odd prime $\ell$ is the coefficient of $X^{\ell-1}$ in $f^{(\ell-1)/2}$ modulo $\ell$. Lean proves the table with the vanishing of this coefficient as the condition. Its interpretation as supersingularity of the smooth curve $y^2=f(x)$ is the classical Deuring–Hasse criterion. For the ordinary–ordinary entry, different readings may remove the two primes from the gcd. [Local coefficient and character sum](../PrimeFactors/CubicHasseCharacter.lean) · [Deuring–Hasse criterion, Theorem 2.1](https://web.math.utk.edu/~finotti/papers/sspol.pdf)

## A window determined by the product

Any $J+1$ consecutive integer translations, starting anywhere, give the full gcd, where
$$J=\left\lfloor\frac{\lfloor\sqrt{48N+1}\rfloor-5}{12}\right\rfloor
\ \le\ \lfloor\sqrt{N/3}\rfloor.$$
The choice of sites uses only $N$. The proof analyzes each prime separately. Modulo $p$, the translation polynomial is the own Hasse invariant times the $p$th power of the polynomial formed with the other prime's index. At field elements this power has the same value as its base. Smoothness makes the latter polynomial nonzero. Its degree $d$ satisfies $2d+1\le q$ and $3d+1\le2p$. Together these imply $(12d+5)^2\le48pq+1$. The first $d+1$ points of the window are distinct modulo $p$, so a nonzero polynomial of degree $d$ cannot vanish at all of them. The identical argument with the primes interchanged settles the other divisor. The polynomial identity itself establishes the coefficient-content statement. [Frobenius identity](../PrimeFactors/CubicHasseFrobenius.lean) · [Nonvanishing across curves](../PrimeFactors/CubicHasseTranslationObstruction.lean) · [Grid bound](../PrimeFactors/CubicHasseContent.lean)

At $N=35$ the four shifts $4,5,6,7$ are sometimes necessary for this fixed starting point. For $f=X^3+X$, the individual gcds are $35,35,35,7$. Deleting the fourth shift would change the result. The direct integer replay also checks all four rows of the table on smooth models, across every starting point modulo 35. This example certifies that a universal rule deleting the last reading fails. The minimum window at larger widths remains open. [Checked example](../PrimeFactors/CubicHasseContentExample.lean) · [Independent integer replay](../tests/test_cubic_hasse_content.py)

For the selected product $1,247=29\cdot43$ and $f=X^3+X$, the public window has 20 positions. The first three readings are $0,860,172$ modulo 1,247. Both the entire window and the full coefficient list give gcd 43. [Independent expansion](../tests/test_cubic_hasse_content.py)

The guaranteed window still has about $\sqrt{N/3}$ readings. They must be acquired, and a gcd must be computed. The theorem supplies a count of sufficient measurements without supplying a faster way to produce them. For the mixed family $X^3+b$ at translation 1, the known positive integer expansion of just one such coefficient already has more than $2^{2044}$ terms at 2,048 bits. Other evaluation methods can have different costs. [Literal count for the special family](../PrimeFactors/CubicHasseSexticCounts.lean)
