# How often a uniform Lucas norm hits either prime

Choose uniformly among products of distinct 1,024-bit primes whose product has 2,048 bits. Given the product, choose any unit trace $P$, then draw one norm $Q$ uniformly from the units modulo the product. **The probability that either prime divides the ordinary Lucas test term, with a unit discriminant, is below $2^{-987}$.** Counting every singular discriminant as a success still gives the same bound. Each product receives equal weight before its norm is drawn. An individual product can have a much higher hit rate, as the small examples below illustrate. [Population proof](../PrimeFactors/UniformLucasLocalPopulation.lean)

## What is counted

Write $N=pq$, $D=P^2-4Q$, and $E=N-(D/N)$, where the symbol is the Jacobi symbol. The Lucas sequence starts with $U_0=0, U_1=1$ and satisfies $U_{j+2}=P U_{j+1}-Q U_j$. With a unit discriminant, a hit means $p\mid U_E$ or $q\mid U_E$. This includes simultaneous hits and integer terms that are already zero. The public term can be evaluated modulo $N$ by powering the recurrence matrix, using $O(\log N)$ modular multiplications. The selected prime pair need not be known to perform the test. The exact counting formula below uses both primes. [Rank proof](../PrimeFactors/VariableLucasRank.lean) · [Local divisibility equivalence](../PrimeFactors/VariableLucasLocalMenu.lean)

For each of the four possible sign pairs $e_p,e_q\in\{-1,1\}$, set

$$
g=\gcd(p-e_p,q-e_q),\quad
z=(g-2)/2,\quad A=(p-e_p-2)/2,\quad B=(q-e_q-2)/2.
$$

All three numerators are even. On the $p$ side there are exactly $A$ regular norms with discriminant sign $e_p$, of which exactly $z$ give a zero at the common index $g$. The corresponding counts on the $q$ side are $B,z$. The local rank theorem equates this zero test with vanishing at the public index $E$. Chinese remaindering combines the coordinates. [Local root count](../PrimeFactors/LucasNormExactCount.lean) · [Exact two-prime count](../PrimeFactors/UniformLucasLocalExact.lean)

| Outcome in one sign pair | Number of unit norms |
|---|---:|
| Only $p$ divides | $z(B-z)$ |
| Only $q$ divides | $(A-z)z$ |
| Both divide | $z^2$ |
| Neither divides, and the discriminant is a unit | $(A-z)(B-z)$ |

Adding the first three rows gives $zB+(A-z)z$. Sum over the four sign pairs, then divide by $(p-1)(q-1)$ for the probability of a hit in one unit draw. Every unit trace has exactly the same probability for this product. If sampling is restricted in advance to unit discriminants as well, the exact denominator is $(p-2)(q-2)$. The number of unit norms rejected by that extra condition is $p+q-3$. The $2^{-987}$ population ceiling also holds for this conditional distribution. [Counting proof](../PrimeFactors/UniformLucasLocalExact.lean) · [Valid norm denominator](../PrimeFactors/UniformLucasNormExact.lean)

## Why the population bound is small

Take $X=2^{1023}$. For each sign pair the two numbers $(p-e_p)/2,(q-e_q)/2$ lie in $[1,X]$, and both coordinates determine their respective primes once the signs are fixed. If their gcd is $d$, at most $\lfloor X/d\rfloor^2$ pairs can contribute. Weighting each such pair by $d$ and summing gives at most $X^2 H_X$, where $H_X\le 1+\log X<720$. Keeping the sign of the unrestricted coordinate gives $2A\le p-1$ and $2B\le q-1$. Together the four sign choices bound the sum of the conditional hit probabilities by $2880X$. The unconditional count of eligible products exceeds $X^2/21{,}000{,}000$. These inequalities give the stated probability without assuming any distribution of primes among residue classes. [Harmonic calculation](../PrimeFactors/UniformLucasLocalPopulation.lean) · [Eligible prime population](../PrimeFactors/ChebyshevPrimeSample.lean)

The union bound applies to multiple draws whose individual norms have the specified uniform law given the product, even when those draws are dependent. With $2^{480}$ such draws, the average probability of at least one regular hit is below $2^{-507}$. A choice of favorable norms after inspecting their outcomes belongs to a different sampling model. [Joint experiment bound](../PrimeFactors/UniformLucasLocalPopulation.lean)

## Direct checks on small products

The census enumerates every unit norm for each product. It derives the local signs by enumerating nonzero squares, then evaluates the ordinary recurrence through the public index. It repeats the checks with trace 1 and a second signed unit trace chosen from the product. Every one of the four sign classes is checked separately. For $209=11\cdot19$, the two types of single-prime hit account for 50 draws, while only 21 draws vanish at both primes. [Reproducible test](../tests/test_uniform_lucas_local.py)

| Product | Unit draws | Singular discriminant | Smaller prime only | Larger prime only | Both | Regular miss |
|---:|---:|---:|---:|---:|---:|---:|
| 35 | 24 | 9 | 2 | 0 | 5 | 8 |
| 91 | 72 | 17 | 10 | 2 | 5 | 38 |
| 209 | 180 | 27 | 40 | 10 | 21 | 82 |
| 221 | 192 | 27 | 18 | 10 | 5 | 132 |
| 323 | 288 | 33 | 8 | 6 | 65 | 176 |
| 437 | 396 | 39 | 28 | 20 | 5 | 304 |

Shallue and Webster describe the ordinary Lucas divisibility test and the rank of apparition in their study of challenge pseudoprimes. The calculation here asks how often one or both primes divide the same test term when the norm ranges over all units for a fixed trace. [Shallue and Webster, *Fast tabulation of challenge pseudoprimes*, §2](https://msp.org/obs/2019/2-1/obs-v2-n1-p25-p.pdf#page=5)
