# One weighted reading identifies both prime classes modulo eight

Suppose two distinct odd primes multiply to a known number $N$. Their product modulo eight leaves four possible unordered pairs of remainders when $N\equiv1\pmod8$, and two otherwise. Give the classes 1, 3, 5 and 7 weights 0, 1, 2 and 4. **The sum of the two hidden weights modulo seven selects exactly one pair** in the appropriate row below. A residue pair describes the last three bits of each prime, with both assignments still possible when the classes differ. [Decoder and minimality proofs](../PrimeFactors/WeightedDivisorResidueCode.lean) · [Product-only orbit counts](../PrimeFactors/DyadicFactorOrbitCount.lean)

| Product modulo 8 | Weight sum modulo 7 | Unordered prime classes modulo 8 |
|---|---|---|
| 1 | 0 | 1, 1 |
| 1 | 1 | 7, 7 |
| 1 | 2 | 3, 3 |
| 1 | 4 | 5, 5 |
| 3 | 1 | 1, 3 |
| 3 | 6 | 5, 7 |
| 5 | 2 | 1, 5 |
| 5 | 5 | 3, 7 |
| 7 | 3 | 3, 5 |
| 7 | 4 | 1, 7 |

Either recovered class can be used in the existing formula for the sum of the primes. It fixes four low sum bits for product classes 3 and 7, five for class 5, and six or seven for class 1 depending on the product modulo sixteen. [Factor-sum formula and precision table](what-one-square-decision-tells-us-about-the-prime-sum.md#what-a-second-answer-can-buy)

## Why seven is the minimum

Fix a positive modulus and one weight for each of the four classes. When the product is 1 modulo eight, the two factors have the same class, so their four doubled weights must all differ. Moduli 1, 2, 3, 4 and 6 have at most three distinct doubled residues.

Modulo five, four distinct weights omit exactly one residue $u$. Reflection $x\mapsto 2u-x$ groups the four occupied weights into two pairs with the same sum. The corresponding two complementary pairs of distinct factor classes have the same product modulo eight. Indeed, all four odd classes multiply to 1 and each is its own inverse. All ten possible class pairs occur for actual distinct primes at most 43. [Lower bound and prime witnesses](../PrimeFactors/WeightedDivisorResidueCode.lean)

If we choose the weights **after** seeing the public product class, five suffices. For product class 1, use weights 0, 1, 2, 3 modulo five. For every other product class, give class 1 weight one and the other classes weight zero. Exactly one of the two possible pairs contains class 1. The doubled-weight argument excludes smaller positive moduli even for this choice. [Product-dependent result](../PrimeFactors/WeightedDivisorResidueCode.lean)

## Computing the fixed reading from the product

Let $F(D)$ sum $w(d\bmod8)$ over every positive divisor $d$ of each integer from 1 through $D$. At $N=pq$, the divisors are $1,p,q,N$. Subtracting the public weight of $N$ from the jump $F(N)-F(N-1)$ gives the desired sum, since $w(1)=0$. The two prefix residues modulo seven suffice even when their subtraction wraps. [Divisor and prefix identities](../PrimeFactors/WeightedDivisorResidueCode.lean)

For example, these four 16-bit products of distinct 8-bit primes all give product class 1. The Lean controls evaluate the prefixes from the products. [Checked examples](../PrimeFactors/WeightedDivisorResidueCode.lean)

| Product | Prime factors | Prefix residues before and at the product | Recovered classes |
|---|---|---|---|
| 44,969 | 193 × 233 | 1, 1 | 1, 1 |
| 47,897 | 211 × 227 | 0, 2 | 3, 3 |
| 45,113 | 197 × 229 | 5, 2 | 5, 5 |
| 38,009 | 191 × 199 | 4, 5 | 7, 7 |

For a cutoff $D$, put $h=\lfloor\sqrt D\rfloor$. The total weight through $t$ is $A(t)=\lfloor(t+5)/8\rfloor+2\lfloor(t+3)/8\rfloor+4\lfloor(t+1)/8\rfloor$. Grouping divisor pairs across the two sides of the hyperbola gives

$$
 F(D)=\sum_{k=1}^{h}\left(w(k\bmod8)\,q+A(q)-A(h)\right),
 \qquad q=\lfloor D/k\rfloor.
$$

Each prefix takes exactly $h$ rows, with one division by the row index per row. At 2,048 bits, separate evaluation of the two prefixes takes at least $2^{1024}$ rows in total. The seven-way lookup is small. Obtaining its input by this formula still costs square-root-scale work. [Grouped evaluator and full-width row bound](../PrimeFactors/WeightedDivisorResidueCode.lean)

A second evaluator groups consecutive rows into runs and reduces the operation count to cube-root scale up to logarithmic factors. The controls above give the same readings with both evaluators. [Grouped calculation, work counts and timings](grouping-eight-periodic-divisor-readings.md) · [Extending the code to higher powers of two](how-many-values-one-additive-reading-needs.md)
