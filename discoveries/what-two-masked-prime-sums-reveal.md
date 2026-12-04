# What two masked prime sums reveal

For the same product $6767$, one choice of a small prime gives $\log(101)/128$ and another gives $\log(67)/128$. These are exact differences of finite sums defined from the public input. The distinction matters for factoring because each value identifies one prime individually. Direct evaluation reaches the primes themselves before the sums are complete. The open question is how to obtain the value to sufficient precision with less work. [Lean proof](../PrimeFactors/MaskedPrimeErrorSlope.lean) · [Independent arithmetic checks](../tests/test_masked_prime_error_slope.py)

## What goes into the measurement

Suppose $N=pq$ with distinct primes $p<q$. Choose a public integer endpoint $X$ and an auxiliary odd prime $d$. Write $\chi(n)=(n/d)$ for the Legendre symbol. For the compact RH proof's case $d\equiv7\bmod 8$, quadratic reciprocity also gives $\chi(r)=(-d/r)$ at odd primes $r$. Thus the sign describes splitting for the negative discriminant $-d$. The finite result itself needs only the Legendre symbol. [Upstream quadratic weight](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L33)

Use the von Mangoldt function $\Lambda$, which equals $\log r$ on positive powers of a prime $r$ and zero elsewhere. At an integer $t>0$, take the compact proof's uncentered progression-modulus-one sum $U_d(t)$. In a second copy $V_{d,N}(t)$, insert the principal character of the given product, which equals one exactly when $\gcd(n,N)=1$.

$$
U_d(t)=\sum_{n=1}^{t}\Lambda(n)(1-\chi(n))
       \left(\frac1n-\frac1t\right),\qquad
V_{d,N}(t)=\sum_{\substack{1\le n\le t\\\gcd(n,N)=1}}
       \Lambda(n)(1-\chi(n))\left(\frac1n-\frac1t\right).
$$

Set $E(t)=U_d(t)-V_{d,N}(t)$ and $S=E(2X)-E(X)$. Only powers of $p$ and $q$ can occur in $E$. If $q\le X$ and $2X<p^2$, subtracting the endpoint weights gives the all-sign identity

$$
2XS=(1-\chi(p))\log p+(1-\chi(q))\log q.
$$

The public test $\chi(N)=-1$ forces opposite signs at the two primes. Call the prime with negative sign $s$. Every power of the positive-sign prime has weight zero. The same holds for every even power of $s$. Consequently $S=\log s/X$ whenever $s\le X$ and $2X\le s^3$. Equality at the cube is allowed because its endpoint weight is zero. The conditions $q\le X$ and $2X\le p^3$ cover either sign assignment. A promise that both primes are 1,024 bits permits the public choice $X=2^{1024}$. [Finite identities and factor recovery](../PrimeFactors/MaskedPrimeErrorSlope.lean)

## How precise the measurement must be

The labels $\log a/X$ for integers $1\le a\le X$ are ordered. Their closest pair is $X-1,X$. For $X\ge2$, the largest uniform radius for strict absolute errors on that candidate set is

$$
\rho_X=\frac{\log(X/(X-1))}{2X}.
$$

Any wider radius lets a midpoint agree with both last candidates. The simpler tolerance $|z-S|<1/(2X^2)$ suffices to identify $s$ uniquely. Given such a measurement, binary search among the labels finds the nearest candidate, and an integer division checks it. At $X=2^{1024}$ this sufficient absolute error is $2^{-2049}$. If four estimates supply the four sums at $X,2X$, an absolute error below $1/(8X^2)$ for each suffices by the triangle inequality. These bounds describe ambiguity among all integer labels, so extra information about possible prime factors can improve them. [Proofs of uniqueness and the exact radius](../PrimeFactors/MaskedPrimeErrorSlope.lean)

The direct calculation scans $2X$ integers to produce both endpoints. A sieve can restrict the sum to prime powers, and every prime divisor encountered in the gcd tests already splits this semiprime. An earlier calculation used Fourier weights on the interval through $\lfloor\sqrt N\rfloor$ to read the smaller factor bit by bit. Here the reciprocal weights, a public sign and two endpoints select either factor's logarithm with an explicit precision requirement. [Earlier missing-term calculation](reading-the-missing-term.md)

## A small product with both sign assignments

Both prime factors of $6767=67\cdot101$ have seven bits. The two chosen values of $d$ are $7\bmod 8$ and give $\chi(6767)=-1$. With $X=128$, the table gives the exact coefficients of $\log s$ in the two measurements and their difference.

| $d$ | $(\chi(67),\chi(101))$ | $s$ | $E(128)/\log s$ | $E(256)/\log s$ | $S/\log s$ |
|---|---|---|---|---|---|
| 7 | $(+1,-1)$ | 101 | $27/6464$ | $155/12928$ | $1/128$ |
| 23 | $(-1,+1)$ | 67 | $61/4288$ | $189/8576$ | $1/128$ |

Using $d=31$ on the same input gives two positive signs and $S=0$. To see the first additional prime power, take $N=35,d=47$. The selected prime is 5, and its cube contributes zero at $t=125$. Increasing $X$ from 62 to 63 puts $2X=126$ just above the cube. The latter slope is exactly $(1/63+1/7875)\log5$. The tests form the two sums separately with gcd checks and rational coefficients for each prime logarithm. [Exact controls](../tests/test_masked_prime_error_slope.py)

## What the shorter RH proof supplies

The compact proof gives an exact rewrite of its weighted prime sum and an eventual one-sided bound on its centered error for fixed admissible parameters. It compares two estimates of the same volume for a lattice of forms built using theta lifts. One estimate uses sufficiently many small forms. The other uses divisibility and the number-field product formula. Their comparison constrains the distribution of primes. The extra gcd mask in $V_{d,N}$ and the need for high-precision values on a specified input are separate additions here. [Pinned finite rewrite](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L30-L52) · [Covolume comparison](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L23-L65) · [One-sided bound](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L103-L141) · [Independent verification](https://math.mit.edu/~drew/shortgrh/)

The upstream proof also works with two auxiliary primes $g_0,g_1$ and an algebraic integer whose product with its conjugate is $g_0g_1$. Its existence argument chooses auxiliary primes meeting its conditions and uses repetition of ideal classes to obtain a suitable pair. Producing the corresponding witness for two unknown prime factors of a prescribed $N$ would require an additional argument. All the finite claims on this page use elementary arithmetic independently of RH. [Admissible primes and norm witness](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Data/AdmissibleData.lean#L19-L41) · [Class-group selection and existence](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Data/DataExist.lean#L33-L45)
