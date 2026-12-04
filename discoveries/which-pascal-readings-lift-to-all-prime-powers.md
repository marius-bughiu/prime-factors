# Which Pascal readings lift to all prime powers?

At $N=91$, the two admissible doubled Pascal readings modulo 5 have ten admissible lifts modulo 25 and fifty modulo 125. Each extra digit can take any value. At $N=40{,}913=163\cdot251$, the field reading 4 modulo 5 has only one lift modulo 125 and three lifts modulo 625. Both patterns follow from the public residue of $2N$. [Lean proof](../PrimeFactors/PascalReadingPrimePowers.lean)

For distinct odd primes $p<q<2p$ let $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$, the representative in $[0,N)$. Set $a=2N$. Over any modulus where a candidate $x$ for $q$ is a unit, its doubled reading is $c=x^2-3x+2-a/x$. The actual factor gives $c=2C$. We consider the image of **all unit classes**. Divisibility by $N$ and the balanced interval can restrict candidate factors further. Calculating the allowed label set from $N$ leaves the actual $C$ undetermined. [Integer identity](../PrimeFactors/FactorSumPascalCoefficient.lean) · [Prime-field reading curve](../PrimeFactors/PascalReadingCurve.lean)

### Every smooth reading lifts

Let $\ell>3$ be a prime coprime to $a$. If $a\not\equiv1\bmod\ell$, every reading attainable modulo $\ell$ admits every compatible lift modulo $\ell^k$, for every $k\ge1$ and every lift of $a$. Thus the number of admissible labels is exactly $\ell^{k-1}$ times the field-image count. Its fraction of all labels stays constant as precision increases. The field count can be obtained from the number of points on the public elliptic curve. [Prime-power count](../PrimeFactors/PascalReadingPrimePowers.lean) · [Field-image count](../PrimeFactors/PascalReadingValueSet.lean)

Multiplication by $x$ gives the cubic $F(x)=x^3-3x^2+(2-c)x-a$. A simple root lifts one digit at a time because its derivative is invertible. If an initial root $x$ is double, the other root is $3-2x$ and its derivative is $(3-3x)^2$. All roots can coincide only at $x=1$, which forces $a=1$ and $c=-1$ in the prime field. This also proves that at $a\equiv1$, every attained label except $-1$ still admits every lift. [Simple-root and lifting proof](../PrimeFactors/PascalReadingPrimePowers.lean)

### The exceptional reading

Suppose $a\equiv1$ and $c\equiv-1\bmod\ell$. Then $x\equiv1\bmod\ell$, and
\[
(c+a)x=(x-1)\bigl((x-1)^2+(a-1)\bigr).
\]
The following conditions apply to the integral lifts of $a$ and $c$.

| Public parameter | Exceptional labels that survive |
|---|---|
| $\ell\mid a-1$ and $\ell^2\nmid a-1$ | At every precision $k\ge2$, exactly $c\equiv-a\bmod\ell^2$. |
| $a-1=\ell^2t$, $\ell\nmid t$ | At precision 3, exactly $c\equiv-a\bmod\ell^3$. For $k\ge4$, write $c=-a+\ell^3b$. Exactly the labels with $b\equiv y^3+ty\bmod\ell$ for some $y$ survive. Every following digit is free. |
| $\ell^3\mid a-1$ | Three digits are again forced. A nonzero fourth digit $b$ survives at every higher precision exactly when it is a cube modulo $\ell$. When $b\equiv0$, the reduced cubic can again have a triple root. |

For the first row write $a-1=\ell t$ and $x=1+\ell y$. After dividing by $\ell^2$ the equation for $b=(c+a)/\ell^2$ reduces to $ty=b\bmod\ell$, with nonzero derivative. For the other rows, $a-1=\ell^2t$ and $c=-a+\ell^3b$ reduce the problem exactly to $y^3+(t-\ell b)y-b=0$ at three fewer digits of precision. The last row can thus be checked at any finite precision even in its remaining singular case. If the linear and constant coefficients of a depressed cubic are divisible by $\ell^2$ and $\ell^3$ respectively, substituting $y=\ell z$ removes another three digits exactly. [Valuation and descent theorems](../PrimeFactors/PascalReadingPrimePowers.lean)

### Reproducing the examples

The counts below enumerate every unit input. The final column independently evaluates the integer binomial for the actual semiprime.

| $N$ | Labels modulo 5, 25, 125, 625 | Actual $2C\bmod625$ |
|---|---|---|
| $91=7\cdot13$ | 2, 10, 50, 250 | 118 |
| $3053=43\cdot71$ | 3, 11, 55, 275 | 369 |
| $40{,}913=163\cdot251$ | 3, 11, 51, 253 | 49 |

At $40{,}913$, the three attainable exceptional readings modulo 625 are 49, 174 and 549. The other two residues congruent to $-2N$ modulo 125 fail the fourth-digit test.

~~~python
from math import comb, isqrt

for n in (91, 3053, 40913):
    counts = []
    for m in (5, 25, 125, 625):
        labels = {(x*x - 3*x + 2 - 2*n*pow(x, -1, m)) % m
                  for x in range(m) if x % 5}
        counts.append(len(labels))
    c = comb(n - 1, 2*isqrt(n)) % n
    print(n, counts, 2*c % 625)
~~~
