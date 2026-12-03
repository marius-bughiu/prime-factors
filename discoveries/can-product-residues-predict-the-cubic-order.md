# Can the last digits of the product predict the cubic order?

Three products leave the same remainder, 5,591, after division by 9,240. Their last nonzero difference orders for the translated cubic $X^3+1$ differ. The orders matter because a known order and the full product give at most three candidate prime factors. [Decoder](how-a-finite-difference-order-determines-the-primes.md) · [Independent prime-index expansions](../tests/test_cubic_hasse_degree_wheel.py)

| Product | Prime factors | Difference order |
| ---: | --- | ---: |
| 596,951 | 673 × 887 | 443 |
| 606,191 | 733 × 827 | 413 |
| 661,631 | 751 × 881 | 440 |

## At least 960 different order residues at each product remainder

Fix a reduced remainder $r$ modulo 9,240 with $r\equiv5\pmod6$. Take $B=2^{1021}$, the smaller prime $q$ from $(6B,7B]$ and the larger $p$ from $(7B,8B]$. Choose $p\equiv5$ and $q\equiv1$ modulo 6. Every product has 2,048 bits. On these intervals the order equals $(p-1)/2$. For each of the 960 residues $0\le d<4620$ for which $2d+1$ is a unit modulo 9,240 and is 5 modulo 6, choose the prime classes

$$p\equiv2d+1,\qquad q\equiv r(2d+1)^{-1}\pmod{9240}.$$

There are more than $2^{2000}$ distinct products **for each** $d$ and $r$ in those ranges. The finite population proof uses Bennett, Martin, O’Bryant and Rechnitzer’s published unconditional bound on primes in progressions as an explicit Lean premise. Products with these endings occur on other branches too. [Finite population proof](../PrimeFactors/CubicHasseDegreeWheel.lean) · [Published estimate, Theorem 1.2](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

## Fixing 484 binary digits

Under the stated Dirichlet GRH estimates, **all** $2^{483}$ endings of the order occur at **each** odd 484-bit ending of the product. Choose $p\equiv2d+1$ modulo $2^{484}$ and $q$ in its inverse class times the target product remainder. CRT combines each restriction with its required class modulo 3. At modulus $3\cdot2^{484}$ the two interval estimates give more than $2^{526}$ primes on *each* side for each specified word. Unique prime factorization and the disjoint intervals therefore give over $2^{1052}$ distinct products for that word. Lean takes the two prime-count endpoint estimates as inputs. Ernvall-Hytönen and Palojärvi derive them under GRH for Dirichlet $L$-functions. [Population proof](../PrimeFactors/CubicHasseDegreeWideWords.lean) · [Published estimates, Corollary 2](https://arxiv.org/abs/2003.01925)

A small unconditional check uses $B=163$. At every odd product remainder modulo 16, all eight order residues modulo 8 appear. The check obtains each degree directly from coefficients of the translated prime-index polynomial. These results rule out recovering the order bits solely from the stated product remainders. Whether information from the *whole* product can recover those bits cheaply remains open. [Bounded replay](../tests/test_cubic_hasse_degree_wheel.py)
