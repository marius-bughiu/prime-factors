# How often the first third determines the prime endings

Choose uniformly from all products of two distinct 1,024-bit primes whose product has 2,048 bits. Fix the prime grid width $d$ before choosing the product $N$. At each site $j=1,\ldots,\lceil d/3\rceil$, supply the parity of the inclusive Jacobi sum through $\lfloor jN/d\rfloor$. With the public product, these readings usually determine both factor endings modulo $d$, up to exchange and simultaneous negation. An ending gives the remainder of a factor after division by $d$. [Population and measured-reading theorem](../PrimeFactors/OddGridFirstThirdPopulation.lean) · [Meaning of the two symmetries](what-a-rational-prefix-grid-determines-at-an-odd-prime.md)

| Prime grid width, chosen in advance | Number of supplied site parities | Fraction of products with an inequivalent rival |
|---|---:|---:|
| $d=2^{127}-1$ | $56{,}713{,}727{,}820{,}156{,}410{,}577{,}229{,}101{,}238{,}628{,}035{,}243$ | Less than $2^{-75}$ |
| $d=1813\cdot2^{500}+1$ (511 bits) | $\lceil d/3\rceil$, between $2^{509}$ and $2^{510}$ | Less than $2^{-458}$ |

The rival can be **any** pair of nonzero residues with the same product. Its residues need not come from another eligible semiprime. The smaller true prime labels the first coordinate in the proof, and unique prime factorization makes the count of sorted pairs equal to the count of distinct products. Both widths have checked primality certificates. The population estimate is unconditional and averages over the stated products. [Measured collision criterion and Lucas–Lehmer certificate](../PrimeFactors/OddGridFirstThirdPopulation.lean) · [511-bit prime certificate](../PrimeFactors/SumResiduePrimePairs.lean)

## Where the losses enter

Write $X=2^{1023}$, so each prime lies in $[X,2X)$. An odd prime in a specified residue class modulo odd $d$ belongs to one class modulo $2d$. At most $H=\lceil X/(2d)\rceil$ integers in the factor interval can belong to that class. Suppose the only information about ambiguity is a list of at most $B$ possible first residues for each nonzero product residue. A choice of the product residue and first residue fixes the second residue. Across the $d$ possible product residues, at most $dBH^2$ pairs qualify. Replacing the count of all possible integers by the unconditional lower bound $X^2<21{,}000{,}000\,\#\mathrm{eligible}$ costs precision. With $B=2\cdot26^4(26^4-1)=417{,}653{,}215{,}200$, this already gives error fractions below $2^{-66}$ and $2^{-449}$. [Per-residue count](../PrimeFactors/OddGridFirstThirdExceptions.lean) · [Unconditional denominator](../PrimeFactors/ChebyshevPrimeSample.lean)

The stronger bounds use the same set of at most $26^4(26^4-1)$ exceptional shapes $(x,y)$ for **every** product residue. Fix the smaller true prime $p$ for the counting argument. If a rival exists, then $q\equiv pxy\pmod d$ for at least one such shape. That leaves at most $26^4(26^4-1)H$ choices of the larger prime for each actual $p$. The existing bound $X\,\#\mathrm{primes}<41{,}056\,\#\mathrm{eligible}$ accounts for having fixed a true prime. Combining the two inequalities gives the table. The calculation uses no assumption about uniformity of primes modulo either width. [Shape count and population transfer](../PrimeFactors/OddGridFirstThirdPopulation.lean) · [Unconditional first-prime count](../PrimeFactors/SquareRootPhasePopulation.lean)

## Cost of the readings

A single increasing scan can share all earlier Jacobi terms. Its final endpoint is exactly $\lfloor\lceil d/3\rceil N/d\rfloor$, which is at least $\lfloor N/3\rfloor$ and exceeds $2^{2045}$ positions for every eligible product. The uniqueness estimate concerns what the supplied parities determine. It gives no practical procedure for obtaining them from a 2,048-bit input, and it gives no per-input guarantee that a particular product has a unique pair of endings. [Direct-scan bound](../PrimeFactors/OddGridFirstThirdPopulation.lean)
