# When every divisor candidate passes independent sign tests

Two sets of twelve Jacobi tests on $N=10{,}947{,}763$ each accept exactly one in 4,096 invertible residue classes over their respective complete periods. In the actual interval for the smaller factor, the first set accepts eight of 317 odd candidates. The second accepts all 317, including all 78 primes. The second construction can give this outcome for **any explicitly supplied finite set of positive odd candidates** and any number of tests. [Plateau theorem](../PrimeFactors/DivisorSignPlateau.lean) · [Bounded controls](../tests/test_divisor_sign_plateau.py)

The earlier continued-fraction search obtains a modulus $d\equiv3\pmod4$ and a square root of $-d$ modulo $N$. With $\gcd(d,N)=1$, quadratic reciprocity forces every odd divisor $c$ of $N$ to satisfy $(c/d)=+1$. Here we use the same square root, **1**, for every test. Choose a positive multiple $L$ of $k!$ and form $d_i=4NLi-1$ for $1\le i\le k$. Then $d_i\equiv3\pmod4$ and $-d_i\equiv1\pmod N$. A prime dividing both $d_i$ and $d_j$ must divide $j-i$, because it is coprime to $4NL$. When $i<j$, the difference divides $k!$, hence also $L$, which excludes that prime. The moduli are therefore pairwise coprime. Each test accepts exactly half of its units and CRT multiplies the fractions. [Pairwise coprimality](../PrimeFactors/DivisorSignPlateau.lean) · [Earlier divisor and complete-period count](what-a-negative-square-says-about-every-divisor.md)

Given a candidate list $C$, take $L=\operatorname{lcm}(k!,\{c:c\in C\})$. Now $-d_i\equiv1\pmod c$ for every listed $c$. Each is a unit at every $d_i$, and the same reciprocity proof gives $(c/d_i)=+1$. Thus even a candidate known to be coprime to $N$ can pass every test. Nothing about the hidden primes enters the choice of moduli. [Formal construction for a finite set](../PrimeFactors/DivisorSignPlateau.lean)

The bounded control drew two distinct 12-bit primes by deterministic hashing and primality testing. Given their product and the common width, the possible odd values of the smaller prime run from 2,675 through 3,307. The table counts every odd number in that interval. Primality was checked separately to count the prime survivors. The only prime surviving the plain construction at twelve tests is 2,897, and $2{,}897\cdot3{,}779=N$. [Generator and exhaustive interval comparison](../tests/test_divisor_sign_plateau.py)

| Number of tests | Plain $L=k!$, odd candidates | Plain, primes | Window included in $L$, odd candidates | Window included, primes |
|---:|---:|---:|---:|---:|
| 0 | 317 | 78 | 317 | 78 |
| 1 | 163 | 42 | 317 | 78 |
| 4 | 34 | 10 | 317 | 78 |
| 8 | 11 | 2 | 317 | 78 |
| 12 | 8 | 1 | 317 | 78 |

With the plain multiplier, the largest modulus here uses 58 bits. With the window included, it uses 2,120 bits. In general, $L\le k!\prod_{c\in C}c$, so the bit lengths and preprocessing work are polynomial in $k$, the bit length of $N$, and the total bit length of the **listed** candidates. A full balanced 2,048-bit interval can contain exponentially many candidates in the input bit length. Listing them to tailor the tests or scanning them to count survivors incurs that cost. The previous full-size study obtained bounds inside its actual intervals using separate character-sum estimates. The complete-period fraction alone supplies no corresponding interval bound. [Earlier interval estimates](sixteen-tests-for-the-smaller-factor.md)
