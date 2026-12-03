# How close a Lucas square certificate comes to its ceiling

For a product $N$ of two distinct 1,024-bit primes, a finite list of integer square tests gives a pointwise upper bound on the chance that a Lucas test passes. Take $k\ge1$, put $L=k+1$, and test $4uvN+(u+v)^2$ and $4uvN+(v-u)^2$ for every $1\le u\le k$ and $u\le v\le 2u$. If every test misses and $L\le2^{338}$, **fewer than one in $4L(L+1)$ valid norms pass**. This applies to every trace coprime to $N$. The full list costs $k(k+3)$ integer square-root checks, including duplicate checks. The large upper limit on $L$ states the range of the proof. [Pointwise theorem](../PrimeFactors/LucasSquareRateSharp.lean) · [Menu and cost](../PrimeFactors/LucasRateSquareMenu.lean)

At $k=16$, 304 misses improve the earlier bound of $1/289$ to **$1/1{,}224$**. At $k=1$ the formula gives $1/24$. A separate result at that particular depth already obtains $1/24$ from a single miss at $N+1$. The event counted here is the congruence at the whole product with a uniformly drawn norm for which both the norm and its discriminant are units. [Earlier menu bound](how-square-tests-bound-the-lucas-pass-rate-of-one-product.md) · [Twin-prime test](../PrimeFactors/LucasRateSquareTests.lean) · [Norm sample and event](how-many-lucas-norms-pass-at-a-fixed-trace.md)

## Why the four gcds give a sharper bound

Write $a=(p-1)/2$ and $b=(q-1)/2$ with $p<q$. The number of valid norms is $(2a-1)(2b-1)$. The passing count is the sum of $(h-1)^2$ over the four gcds $h=\gcd(a+i,b+j)$ with $i,j\in\{0,1\}$. Choose a largest gcd and write $a+i=hu$, $b+j=hv$. The failed square tests imply $u\ge L$. The reduced cofactors are coprime, so $v\ge u+1$. [Exact counts](../PrimeFactors/LucasNeighborRateGap.lean) · [Cofactor inequalities](../PrimeFactors/LucasNeighborConcentration.lean)

If $u\ge2L+1$, the largest term bounds all four, and $(2L+1)^2>4L(L+1)$ gives room for them. If $L\le u\le2L$, the other three terms together are bounded by $(u-1)^2+(v-1)^2+(u+v-1)^2\le14u^2$. The denominator is at least $2u(h-1)\bigl(2v(h-1)+v\bigr)$. Its extra term covers the other three terms whenever $h-1>28u^2$. The sufficient size condition $a\ge256L^3$ ensures this throughout the second case. For small inputs a size hypothesis matters. At $19\cdot29=551$, the four tests for $k=1$ all miss and 21 out of 459 norms pass, more than one in 24. [Arithmetic proof](../PrimeFactors/LucasSquareRateSharp.lean) · [Small check](../tests/test_lucas_square_rate_sharp.py)

## How closely the bound can be approached

For every fixed $L=k+1\ge2$, consider $p=2hL-1$ and $q=2h(L+1)+1$ as **odd integers**. One gcd is exactly $h$. Lean proves there is an unbounded arithmetic progression of $h$ on which the entire menu misses and the ratio of the four-cell mass to $(p-2)(q-2)$ satisfies

$$
\frac{1-2/h}{4L(L+1)}
\;\le\; \frac{\text{four-cell mass}}{(p-2)(q-2)}
\;<\; \frac{1}{4L(L+1)}.
$$

Each smaller square test is a quadratic polynomial in $h$ with nonzero discriminant. For each such polynomial one can choose a fresh prime and a residue at which the value is a nonsquare. Combining these restrictions gives the progression. The finite-field step uses the fact that the sum of all square residues modulo a prime greater than three is zero. A nonzero translation of a scaled square cannot always be a square, since its image would be the whole square set with a different sum. This proves sharpness for the integer gcd model. Infinitely many simultaneous prime values of the two linear forms would require an additional theorem. [Sharpness theorem](../PrimeFactors/LucasSquareRateSharpFamily.lean) · [Simultaneous nonsquare progression](../PrimeFactors/LucasSquareRateSharpObstructions.lean)

Finite prime examples show how closely actual passing rates can approach the ceiling. The pairs below were selected from the consecutive-cofactor family. Each pair has equal prime bit widths and satisfies $a\ge256L^3$. The checks use $N$ alone for the square menu and use the displayed primes for the independent counts. [Checked example](../PrimeFactors/LucasSquareRateSharpFamily.lean) · [Independent replay](../tests/test_lucas_square_rate_sharp.py)

| $k$ | $p,q$ | Square tests, all misses | Passing / valid norms | Fraction of the ceiling |
|---:|---|---:|---:|---:|
| 2 | 16,451 and 21,937 | 10 | 7,513,117 / 360,808,815 | 99.9503% |
| 16 | 2,515,523 and 2,663,497 | 304 | 5,473,780,225 / 6,700,077,605,895 | 99.9975% |
