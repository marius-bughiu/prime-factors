# Which binomial endings survive a fixed product prefix?

Knowing 222 leading bits of the product, its 257 trailing bits, and 222 leading bits of its reduced binomial coefficient can leave **all** $2^{256}$ possible endings of that coefficient. Under explicit prime-count estimates, each ending occurs on more than $2^{1068}$ distinct products of two 1,024-bit primes. A predictor that also reads the middle bits of the product has additional information outside this theorem. [Lean proof](../PrimeFactors/PascalPrefixPopulation.lean)

## What is held fixed

Write $N=pq$ and $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$, with both numbers padded to 2,048 bits. Choose one odd word $r$ of 257 bits, allowing leading zeroes. The construction fixes $N\bmod 2^{257}=r$ and the leading 222 bits of both $N$ and $C$. For every 256-bit word $c$, there are products in the same two prime intervals for which $C\bmod 2^{256}=c$. The products can differ in their other bits.

Put $P=6\cdot2^{1021}$, $Q=7\cdot2^{1021}$, and $W=2^{800}$. The smaller primes lie in $(P,P+W]$, the larger ones in $(Q+8,Q+8+W]$. The prime intervals imply $p<q<2p$. Over the entire rectangle the identities for the two fixed words are

$$
\left\lfloor\frac{N}{2^{1826}}\right\rfloor=42\cdot2^{216},
\qquad
\left\lfloor\frac{C}{2^{1826}}\right\rfloor=49\cdot2^{215}.
$$

The shift by eight keeps the lower edge of the second interval above a boundary for $C$. The bounds use the exact identity $2C=q^2-3q+2-2p$. [Derivation of the binomial identity](../PrimeFactors/FactorSumPascalCoefficient.lean)

## How the prescribed endings are realized

For $q=2u+1$, the equation $4u^3-(2c+1)u-r-c=0$ has exactly one solution modulo $2^{257}$. Set $q\equiv2u+1$ and $p\equiv2u^2-u-c$ at the same modulus. Both classes are odd and their product is $r$. Every prime pair in the two resulting classes has the prescribed 256-bit ending of $C$. [Dyadic permutation proof](../PrimeFactors/PascalResidueSuffix.lean)

The counting hypothesis consists of upper and lower prime-count estimates at the endpoints of the two intervals in each reduced residue class. Corollary 2 of Ernvall-Hytönen and Palojärvi gives these estimates under Dirichlet GRH. Lean takes the endpoint inequalities as assumptions and proves their finite consequence. The resulting lower bound exceeds $2^{534}$ primes in each class and interval. Unique prime factorization and the separation of the intervals make all pairwise products distinct. [Corollary 2](https://arxiv.org/pdf/2003.01925#page=2) · [Lean transfer of the endpoint bounds](../PrimeFactors/WideResiduePrimeSupply.lean)

## Two unconditional 2,048-bit examples

Two explicit products agree on 245 leading bits and 260 trailing bits. Their reduced binomial coefficients agree on 246 leading bits. One coefficient ends in 256 zeros, the other in 256 ones. Thus every one of the 256 positions changes on the same pair of examples. Some middle product bits differ. These two witnesses and their factorizations have been verified in Lean without a hypothesis on prime distribution. The much larger count above uses the endpoint estimates.

To reproduce the examples, fix the shared product ending to one modulo $2^{257}$, choose the zero and all-ones coefficient endings, and solve for the four prime classes. The generator searches for primes in those classes inside the same two intervals. It uses a known 513-bit prime divisor of each candidate minus one to build short primality certificates. Lean verifies the four primes, both products, the common words and the opposite canonical binomial endings. This constructs examples from chosen primes. [Certificate generator](../experiments/pascal_opposite_endings.py) · [Download the verified Lean certificate](https://marius-bughiu.github.io/prime-factors/proofs/pascal-opposite-endings-2048.lean)

## A direct small control

For $768<p\le896$ and $904<q\le1023$, there are 23 prime products whose leading three bits are 110 and whose low four bits are 0101. Their reduced coefficients all start with 011 when padded to 20 bits. Computing the binomial coefficients directly gives this distribution.

| Three low bits of $C$ | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Number of distinct products | 3 | 3 | 2 | 5 | 3 | 2 | 2 | 3 |

For example, $803701=811\cdot991$ gives $C=488744$ ending in 000, while $790037=829\cdot953$ gives $C=451847$ ending in 111. This finite enumeration is unconditional. [Reproduce the enumeration](../experiments/pascal_prefix_population.py)
