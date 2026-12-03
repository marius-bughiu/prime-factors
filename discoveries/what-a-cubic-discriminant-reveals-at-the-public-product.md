# What a cubic discriminant reveals at the public product

Given distinct odd primes with public product $N=pq$, choose two public coefficients $r,s$. For the polynomial $X^3-rX^2+sX-1$, compute its integer discriminant and one Jacobi symbol,

$$
\Delta=r^2s^2-4r^3-4s^3-27+18rs,\qquad J=(\Delta/N).
$$

Call a local cubic *mixed* when it has one linear factor and one irreducible quadratic factor. A negative public sign says that exactly one prime has mixed type. A positive sign says both primes have mixed type or neither does. At a prime of nonmixed, nonzero discriminant the cubic either splits into three distinct linear factors or stays irreducible. A zero sign means at least one reduction has a repeated root. Computing the sign takes one polynomial evaluation and the Euclidean Jacobi algorithm on public data. It leaves the two primes unlabeled. The connection between discriminant sign and parity of a Frobenius permutation is classical and appears in Grantham’s Jacobi step. [Local proofs](../PrimeFactors/CubicDiscriminantGate.lean) · [Public-symbol and CRT theorems](../PrimeFactors/CubicDiscriminantPopulation.lean) · [Grantham, *Frobenius Pseudoprimes*, §3](https://arxiv.org/abs/1903.06820)

## Exactly how many coefficient pairs yield each sign?

Write $V_p=p^2-p+1$ for the number of regular coefficient pairs modulo $p$. Exactly $(V_p-1)/2$ of them are mixed and $(V_p+1)/2$ have square discriminant. Consequently there is **one more positive than negative coefficient pair** over the public product. The exact counts are $(V_pV_q+1)/2$ positive, $(V_pV_q-1)/2$ negative, and $N^2-V_pV_q$ zero. Both coefficients range independently over all residues modulo $N$. [Counting proof](../PrimeFactors/CubicDiscriminantPopulation.lean)

To see the local mixed count, write a mixed cubic uniquely as $(X-c^{-1})(X^2-bX+c)$. Its only base-field root determines $c$, and the quadratic coefficient then determines $b$. For each $b$, exactly $(p-1)/2$ choices of $c$ make $b^2-4c$ a nonsquare. Every such $c$ is nonzero. On the irreducible side, Frobenius cycles all three roots. Their Vandermonde product is fixed by that cycle and gives a square root of the discriminant in the base field. [Parameterization and square criteria](../PrimeFactors/CubicDiscriminantGate.lean) · [Nonsquare counts](../PrimeFactors/CRTScreenCount.lean)

The positive cell also has an exact type breakdown. With $g=\gcd(3,p-1)$, the irreducible count is $(p^2+p+1-g)/3$, and the completely split count is $((p-1)^2-3(p-1)+2g)/6$. Thus $g=3$ for $p\equiv1\pmod3$ and $g=1$ for the other odd primes, including $p=3$. At $3$ the nine coefficient pairs comprise two singular, three mixed, four irreducible, and zero completely split rows. [Irreducible family](../PrimeFactors/CubicIrreducibleFamilyCount.lean) · [Split and mixed counts](../PrimeFactors/CubicDiscriminantPopulation.lean)

At $N=35$, an independent check enumerates all $1,225$ coefficient pairs. Direct root and derivative counts modulo 5 and 7 give 452 positive, 451 negative, and 322 zero. The same test checks all rows at each odd prime through 31 and at the products 15, 35, and 77. [Reproducible tests](../tests/test_cubic_discriminant.py)

## Conditioning the two cubic readings

Draw a pair of distinct 1,024-bit primes uniformly from the repository’s eligible population, then draw the coefficients uniformly among pairs with a prescribed nonzero Jacobi sign at that product. For the two central trace congruences, the mean probability that both pass is below $2^{-998}$ after selecting the positive sign and below $2^{-997}$ after selecting the negative sign. This follows by keeping the previously bounded numerator and charging the smaller denominator. The positive cell contains at least half the regular rows and the negative cell at least one third. This estimate concerns one draw under the specified distribution. An individual chosen coefficient pair can pass at a much higher rate if its structure favors the congruences. [Sign-conditioned rate](../PrimeFactors/CubicDiscriminantConditioning.lean) · [Original uniform coefficient bound](../PrimeFactors/CubicCoefficientPopulation.lean)
