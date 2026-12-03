# How square tests bound the Lucas pass rate of one product

Given just the product $N$ of two distinct 1,024-bit primes, can we tell when random Lucas norms are a poor choice for this particular input? Choose a positive integer $k$. For each $1\le u\le k$ and $u\le v\le 2u$, test whether either of these integers is a square.

$$4uvN+(u+v)^2, \qquad 4uvN+(v-u)^2.$$

If every test misses, **fewer than one in $(k+1)^2$ admissible norms pass the whole-product Lucas test**. This applies to every trace coprime to $N$. An admissible norm and its discriminant must both be coprime to $N$. The full list costs $k(k+3)$ integer square tests, including repeats. A square leaves this particular upper bound undecided. [Executable check and proof](../PrimeFactors/LucasRateSquareMenu.lean) · [Definition of the tested norms](how-many-lucas-norms-pass-at-a-fixed-trace.md)

For $N=620{,}021$, all 304 tests at $k=16$ miss. Before testing a single norm or knowing either prime, this certifies a rate below $1/289$. With the factors supplied for an independent check, $p=739$, $q=839$ give exactly 85 passing choices among 616,869. The example was selected to illustrate the certificate. Ordinary midpoint search checks two positions on this input. The rate bound estimates the chance of a whole-product pass and gives no bound on one-prime matches. [Finite replay and boundary cases](../tests/test_lucas_neighbor_concentration.py) · [One-prime sampling result](how-often-a-uniform-lucas-norm-hits-either-prime.md)

For sufficiently large primes compared with $k$, the same misses certify a stronger rate below $1/[4(k+1)(k+2)]$. At 1,024-bit prime width and $k=16$, this gives one in 1,224. [Sharper estimate and its size requirement](how-close-a-lucas-square-certificate-comes-to-its-ceiling.md)

To see why the certificate works, write $a=(p-1)/2$ and $b=(q-1)/2$. For one of the four gcds $h=\gcd(a+i,b+j)$, write $a+i=hu$ and $b+j=hv$. The width assumptions give $u\le v\le2u$. Since $p=2hu\pm1$ and $q=2hv\pm1$, the square $(uq+vp)^2$ equals one of the two test values. Every normalized cofactor $u$ therefore exceeds $k$ when the tests miss. Consequently $(k+1)(h-1)\le a$ in each cell. The sum of the four squared contributions is the number of passing norms. Away from twin primes the denominator exceeds $4a^2$, and the twin case would have been seen at $u=v=1$. The argument applies more generally whenever $0<a<b$ and $b+1\le2a$. [Four-cell count](when-many-norms-pass-at-one-fixed-product.md) · [Square identities](../PrimeFactors/LucasRateSquareTests.lean)
