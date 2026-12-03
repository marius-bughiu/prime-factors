# How often an irreducible cubic permutes its roots

Fix two distinct odd primes of the same bit width. In the field modulo one prime $p$, choose uniformly among the irreducible cubics $f(X)=X^3-AX^2+BX-1$. **The chance that powering the roots by the partner $q$ permutes them is below $6/p$.** This holds for each pair of primes. For a 1,024-bit $p$ the ceiling is below $2^{-1020}$. The exact count below explains why even a tiny gap between the primes can leave very few successful coefficient pairs. [Finite probability theorem](../PrimeFactors/CubicIrreducibleFamilyCount.lean)

## Which coefficient pairs match?

Let $M=p^2+p+1$, $C=\gcd(3,p-1)$, and $G(h)=\gcd(M,h)-\gcd(C,h)$. The total number of irreducible coefficient pairs is $(M-C)/3$. Among them the exact number of matches is

$$
\frac{G(q-1)+G(|q-p|)+G(q+p+1)}{3}.
$$

The formula also covers every positive integer exponent $q$, including $q=p$, when all the cubics match. The small probability requires a distinct partner. [Exact count and hypotheses](../PrimeFactors/CubicIrreducibleFamilyCount.lean)

An irreducible cubic modulo $p$ has three distinct roots in its splitting field. Starting from any one root $u$, they are $u,u^p,u^{p^2}$. Their product is one, so $u^M=1$. Conversely, each solution to $u^M=1$ outside the base field gives such a cubic. Its three conjugate roots determine the same two coefficients. The $C$ solutions already in the base field must be removed before dividing by three. Irreducible polynomial counts with a prescribed constant coefficient have earlier general formulas. [Frobenius orbits and coefficient-pair proof](../PrimeFactors/CubicIrreducibleFamily.lean) · [J. L. Yucas, *Irreducible polynomials over finite fields with prescribed trace/prescribed constant term*](https://doi.org/10.1016/j.ffa.2005.04.006)

For the powered roots to match, $u^q$ must equal one of the three conjugates. Those alternatives are disjoint because $u$ lies outside the base field. They respectively require $u^{q-1}=1$, $u^{|q-p|}=1$ and $u^{q+p+1}=1$. In the third case use $u^{p^2}u^{p+1}=1$. Each equation counts exactly $G(h)$ eligible roots. Once one image is a conjugate, the other two images are its Frobenius conjugates and the whole root set is permuted. [Three power equations](../PrimeFactors/CubicIrreducibleFamilyCount.lean) · [Set permutation](../PrimeFactors/CubicIrreducibleFamily.lean)

## What changes when the primes are close?

When $q=p+d$ with $d\ge2$, **at most $(2d^2-2d+3)/3$ irreducible cubics can match at the smaller prime**, independently of the size of $p$. Modulo $q-1$ one has $p\equiv1-d$, so the first branch gcd divides $d^2-3d+3$. The middle gcd divides $d$. For the last branch, $4M=(2p+d+1)(2p-d+1)+(d^2+3)$. Each branch count removes at least one base-field solution. The denominator grows quadratically with $p$, so for a fixed gap the successful fraction is $O(1/p^2)$. [Fixed-gap bound](../PrimeFactors/CubicIrreducibleFamilyGap.lean)

For twin primes the classification is exact at both ends.

- At the **smaller prime** $p$, two cubics match if $p\equiv2\pmod7$. Every other residue gives zero.
- At the **larger prime** $p$, four cubics match when $p\equiv3\pmod{13}$ and two more match when $p\equiv4\pmod7$. These conditions can both hold. At the selected twin pair $2081,2083$, Lean checks that six cubics match at the larger prime. [Both twin formulas and the six-cubic example](../PrimeFactors/CubicIrreducibleFamilyGap.lean)

## Checks using actual polynomials

The bounded test tries every coefficient pair, rejects cubics with a base-field root, and computes powers of $X$ in the quotient by each remaining cubic. It checks which Frobenius conjugate is reached. For $p=107,q=109$, the two matching pairs are $(A,B)=(48,58)$ and $(58,48)$. In both quotients $X^7=1$ and $X^{109}=X^{107^2}$. [Independent quotient-ring enumeration](../tests/test_cubic_irreducible_family.py)

| Local prime $p$ | Partner $q$ | Irreducible cubics | First image $u$ | Second image $u^p$ | Third image $u^{p^2}$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 7 | 10 | 0 | 0 | 0 |
| 7 | 11 | 18 | 0 | 0 | 6 |
| 23 | 29 | 184 | 2 | 0 | 0 |
| 23 | 37 | 184 | 0 | 2 | 0 |
| 29 | 37 | 290 | 0 | 0 | 22 |
| 107 | 109 | 3,852 | 0 | 0 | 2 |
| 109 | 107 | 3,996 | 0 | 0 | 2 |

The probability concerns a uniform coefficient pair conditional on irreducibility at the specified prime. The exact gcd formula uses both primes. In a product-only test, characteristic data of the powered companion matrix can be computed without knowing the factors, by repeated squaring modulo the product. Interpreting a local match through the formula assumes access to the relevant prime field. Reducible cubics and deliberately chosen coefficients require their own counts. [Public matrix readings](../PrimeFactors/CubicPartnerReadings.lean) · [Trace and root permutation](../PrimeFactors/CubicRootPermutation.lean)
