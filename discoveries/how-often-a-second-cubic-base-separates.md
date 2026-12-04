# How often does a second cubic base separate the factors?

With one nontrivial cubic root already supplied at both primes of $N=pq$, **half** of the eligible residue classes give a second root whose gcd reveals a factor. Among eligible classes with a different residue modulo $N$ from the reference, **two thirds** succeed. The cost lies in obtaining the roots. For two distinct 1,024-bit primes, fewer than one in $2^{2045}$ of the unit classes compatible with the specified padding and character sign give a separating root. [Class counts and full-width bound](../PrimeFactors/CubicBaseClassPopulation.lean)

## What is being counted?

Let $p,q$ be distinct primes congruent to one modulo three, both coprime to 18,480. Fix a reference $r$ satisfying $r^2+r+1=0$ modulo $N$. Work in unit residue classes modulo $18480Nd$, where $d$ is an odd prime coprime to $18480N$. Restrict to $s\equiv1\pmod{18480}$ and Legendre symbol $(s/d)=-1$. The Chinese remainder theorem gives $K=(d-1)/2$ such classes for **each** invertible residue modulo $N$. The sampling population therefore has $(p-1)(q-1)K$ equally weighted classes. [CRT count](../PrimeFactors/CubicBaseClassPopulation.lean)

A second root of $s^2+s+1=0$ must equal either $r$ or $r^2$ at each prime. These are the two nonidentity cube roots at that prime. The four combinations each have $K$ classes. Matching $r$ at exactly one prime makes $\gcd(s-r,N)$ that prime and $\gcd(s-r^2,N)$ the other. Thus there are $2K$ separating classes among $4K$ eligible classes. Excluding the entire orientation $s\equiv r\pmod N$ leaves $3K$ eligible classes, including $s\equiv r^2\pmod N$, which fails. Merely choosing a different integer representative can leave its orientation unchanged. [Gcd classification](../PrimeFactors/CubicBaseAgreement.lean)

## Four prime representatives

Take $N=2257=37\times61$, $r=164{,}675{,}281$, and $d=729{,}913{,}799$. The four primes below are each one modulo 18,480, and each has Legendre symbol $-1$ at $d$.

| Prime $s$ | $s\bmod37$ | $s\bmod61$ | $\gcd(s-r,N)$ | $\gcd(s-r^2,N)$ |
|---:|---:|---:|---:|---:|
| 57,583,681 | 26 | 47 | **61** | **37** |
| 104,763,121 | 26 | 13 | 1 | 2,257 |
| 164,675,281 | 10 | 47 | 2,257 | 1 |
| 545,529,601 | 10 | 13 | **37** | **61** |

The four orientations occupy 1,459,827,596 of 788,306,901,840 padding-compatible, sign-negative unit classes. Exactly 729,913,798 separate, or **one in 1,080** of that population. Lean proves the existence of arbitrarily large prime representatives in each eligible class by Dirichlet's theorem. For a finite prime cutoff, a count of the actual primes in each class would be needed to convert these class proportions to prime proportions. [Existence theorem and checked representatives](../PrimeFactors/CubicBaseClassPopulation.lean) · [Independent arithmetic and smaller exhaustive CRT census](../tests/test_cubic_base_class_population.py)

All four cubes contribute to the pinned release's **uncentered** class-one prime sum at $M=18480N$ and any $T>545{,}529{,}601^3$. For each prime $s$ in the table, $s^3\equiv1\pmod M$, and the term is $2\log(s)(1/s^3-1/T)>0$. The fixed $d$ is prime and lies in the prescribed auxiliary class $M/2-1\pmod M$. A scalar value of the sum combines these terms with any others present. The classification starts once two base labels have been obtained. A direct scan through the largest cube would encounter 3,892,435,605,338,212,080 noninitial progression entries. Bounding the work to obtain two suitable bases below a chosen cutoff requires a separate argument. [Pinned weight definition](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L60) · [Pinned progression and auxiliary class](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L152-L172) · [Single-base calculation](when-a-prime-power-in-the-rh-sum-fails-to-separate.md)

For a second equal-width example, $530{,}683=601\times883$ has exactly four such roots modulo $N$. Relative to 156,836, the roots 161,043 and 369,639 give gcds 601 and 883 respectively. The other roots, 156,836 and 373,846, give $N$ and 1. Ordinary Fermat factorization takes 14 midpoint tests including the square. [Independent census](../tests/test_cubic_base_class_population.py) · [Two norm representations for this example](when-two-eisenstein-norm-representations-give-the-factors.md)
