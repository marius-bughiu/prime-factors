# What happens when the public exponent is N² plus or minus one?

On the selected input $N=533{,}983=523\cdot1{,}021$, raise 3 to the power $N^2+1$ modulo $N$. The result is 159,277. Its difference from 1 has gcd 1,021 with the product. For every $1\le k,c\le3$, both exponents $kN\pm c$ miss every pair of bases from 1 through 4 on this same input. The ordinary midpoint benchmark takes 42 tests. [Lean check](../PrimeFactors/QuadraticPowerMenuPopulation.lean) · [Independent replay](../tests/test_quadratic_power_menus.py)

Among all 2,048-bit products of distinct 1,024-bit primes, the following are unconditional upper bounds on the fraction admitting equal powers at **either** prime, for any two distinct positive bases up to the stated height. Testing one chosen pair requires two modular powers and a gcd. The bounds include every possible choice of the bases for each product. [Population proof](../PrimeFactors/QuadraticPowerMenuPopulation.lean) · [Denominator](../PrimeFactors/ChebyshevPrimeSample.lean)

| Maximum base | Either exponent $N^2\pm1$ | Positive exponent $N^2+1$ alone |
| --- | --- | --- |
| $2^{16}$ | below $2^{-460}$ | below $2^{-469}$ |
| $2^{256}$ | below $2^{-219}$ | below $2^{-227}$ |
| $2^{384}$ | below $2^{-92}$ | below $2^{-98}$ |

Suppose $a^E$ and $b^E$ match at $p$ and let $d=\gcd(p-1,E)$. Then $p$ divides $a^d-b^d$, and $p\equiv1\pmod d$ forces $q^2\equiv\mp1\pmod d$. A small $d$ limits the number of large primes dividing the difference. A large $d$ puts both $p$ and $q$ into a short list of residue classes. For either sign, the number of allowed residues for $q$ is at most the number of divisors of $d$. Counting weighted pairs of positive divisors gives the head and tail estimates used for $N^2-1$. [Modular roots](../PrimeFactors/QuadraticPartnerRoots.lean) · [Divisor estimates](../PrimeFactors/DivisorWeightedTail.lean)

For $N^2+1$ there is a sharper geometric count. At every $d>1$, each root $r$ of minus one gives positive integers $x,y$ with $x^2+y^2=d$, $y$ invertible modulo $d$, and $x\equiv ry\pmod d$. A point $(x,y)$ determines both $d$ and $r$. Counting the points in a square gives at most $T$ roots across all moduli from 1 through $T$, including the root at 1. The corresponding reciprocal-square tail above $T$ is at most $2/T$. Direct enumeration gives cumulative counts 8, 30 and 120 through moduli 16, 64 and 256. [Finite geometric argument](../PrimeFactors/NegativeSquareRootMean.lean) · [Enumeration](../tests/test_quadratic_power_menus.py)

At twenty bits the two signs pick out different products. Among all 1,718 eligible inputs, bases 1 through 4 give a collision for the minus sign alone on 284 products, the plus sign alone on 38, and both signs on 3. The other 1,393 have no match. A separate bound permits coprime coefficients in $kN^2\pm c$. [Census](../tests/test_quadratic_power_menus.py) · [Varying the coefficients](how-often-primitive-quadratic-exponents-match-one-prime.md)
