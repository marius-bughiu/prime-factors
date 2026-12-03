# How often a unit twist preserves the cubic coefficient

Fix two distinct primes $p=6a+5$ and $q\equiv1\pmod3$ with $p<2q$. For $N=pq$, keep the translation at 1 and vary the unit constant $b$ in $X^3+b$. The reading is the integer coefficient of $X^{N-1}$ in $((X+1)^3+b)^{(N-1)/2}$. The mixed-prime identity makes the reading zero modulo $p$ for every unit $b$. It is also zero modulo $q$ for at most the following number of the $q-1$ possible unit residues there. [Local coefficient and composite identity](../PrimeFactors/CubicHasseSeparation.lean) · [Unit-twist bound](../PrimeFactors/CubicHasseUnitTwists.lean)

| Order of the primes | Maximum number of bad unit residues modulo $q$ |
| --- | ---: |
| $p<q$ | $\lfloor(q-6)/9\rfloor$ |
| $q<p<2q$ | $\lfloor(2q-6)/9\rfloor$ |

Each bad residue lifts to exactly $p-1$ bad units modulo $N$. Thus a uniformly chosen unit gives a reading with gcd exactly $p$ on at least $8/9$ of the choices when $p<q$, and at least $7/9$ when $q<p<2q$. The bounds include finite-size rounding. They describe the distribution of an exact coefficient whose acquisition cost remains significant. [CRT count for the integer reading](../PrimeFactors/CubicHasseUnitTwistsCRT.lean)

To see the improvement over varying the translation, put $h=3a+2$ and let $G_b(t)$ denote the coefficient of $X^{2h}$ in $((X+t)^3+b)^h$. Every surviving power of $t$ has the form $3k+2$. Write $G_1(t)=t^2P(t^3)$. The coefficient of $t^{3k+2}$ in $G_b(t)$ equals the corresponding coefficient in $G_1(t)$ times $b^{a-k}$. In particular, $G_b(1)=b^aP(b^{-1})$. Reciprocation permutes the units, so at most $\deg P$ choices can vanish. Since $3\deg P+2=\deg G_1$, the degree bound for translations gives the sharper unit counts above. [Reciprocal evaluation and degree identity](../PrimeFactors/CubicHasseUnitTwists.lean) · [Translation counts](../PrimeFactors/CubicHasseSexticCounts.lean)

The compressed polynomial also has a known exact degree. Its coefficient at $k$ is nonzero precisely when $k\le a$ and $3k+2+((p-1)\bmod q)<q$. In particular the active degrees are consecutive, beginning at zero and ending at
$$\min\left(a,\left\lfloor\frac{q-3-((p-1)\bmod q)}{3}\right\rfloor\right).$$
This integer is another upper bound on the number of bad unit residues. It accounts for the exact position of the binomial carry when the two primes are specified in a proof. [Exact support and degree](../PrimeFactors/CubicHasseUnitTwistDegree.lean)

For $11\cdot19=209$, the only bad residue modulo 19 is 8. Exactly 10 of the 180 unit choices fail, attaining the first bound of one bad field residue. For $23\cdot19=437$, the only bad residue modulo 19 is 6, giving 22 failures among 396 units. The regression test directly computes the integer coefficient for every unit of both products. At 2,048 bits the literal positive integer sum has more than $2^{2044}$ terms for positive representatives. The probability bound does not supply an efficient way to evaluate those coefficients. [Small exhaustive replay](../tests/test_cubic_hasse_unit_twists.py) · [Literal cost](../PrimeFactors/CubicHasseSexticCounts.lean)

For $3,953=59\cdot67$, every unit succeeds. Computing the public sum at $b=1$ gives 3,717 modulo 3,953 and gcd 59. Evaluating its coefficients separately across all unit residues of both primes checks all $58\cdot66$ public units by CRT. [Independent expansion](../tests/test_cubic_hasse_unit_twists.py)
