# Which prime powers determine the circle count?

The products 437 and 493 have the same last three binary digits. Their prime factors add to 42 and 46 respectively. A circle count distinguishes these two possibilities. At squared radius 437 the circle contains no new lattice points with $0<a<b$. At 493 it gains $(3,22)$ and $(13,18)$. What arithmetic would we need to predict the difference without scanning the circle? A count using individual prime powers misses it. A second count using pairs of prime powers supplies exactly the missing bit. [Why circle growth gives a factor-sum bit](what-survives-the-adjacent-divisor-prefix.md) · [Checked prime-pair formula](../PrimeFactors/WedgePairPowerPrefix.lean)

## Two counts with different jobs

Let $W(D)$ count positive integer pairs $a<b$ with $a^2+b^2\le D$. For any positive integer $m$ define

$$A_D(m)=\lfloor\sqrt{D/m}\rfloor+\lfloor\sqrt{D/(2m)}\rfloor.$$

This counts positive square and twice-square multiples of $m$ up to $D$. In the sums below every prime is $1\bmod4$ and every exponent is positive. Terms with denominators greater than $D$ vanish. Define

$$F(D)=\sum_{p,i}A_D(p^i),\qquad U(D)=\sum_{p<q,\,i,j}A_D(p^iq^j).$$

Then for some nonnegative integer $t$,

$$W(D)=F(D)+2U(D)+4t.$$

The arithmetic identities expressing the two terms as counts of prime powers are proved in Lean. Their connection to the disk count uses Jacobi's classical two-square counting formula as an explicit premise. At a prime $p\equiv1\bmod4$ with exponent $e$, the local representation count is $e+1$. Expanding the product of these local counts gives the single-prime terms, then the unordered pairs, then a multiple of four after dividing out the symmetry of the circle. A prime $3\bmod4$ with odd exponent forbids a representation. [Local and global expansions](../PrimeFactors/WedgeSecondOrder.lean) · [Indexing the pairs without factoring the cutoff](../PrimeFactors/WedgePairPowerPrefix.lean) · [Jacobi's identity](https://dlmf.nist.gov/27.13.E7)

| Cutoff reached | $W$ before → after | $F$ before → after | $U$ before → after |
| ---: | ---: | ---: | ---: |
| $65=5\cdot13$ | 18 → 20 | 18 → 18 | 0 → 1 |
| $437=19\cdot23$ | 154 → 154 | 116 → 116 | 19 → 19 |
| $493=17\cdot29$ | 175 → 177 | 129 → 129 | 23 → 24 |
| $1105=5\cdot13\cdot17$ | 404 → 408 | 264 → 264 | 70 → 70 |

The formula gave the right residue modulo four at every cutoff from 0 through 4,096. Omitting the pair term gave the wrong residue at 1,867 cutoffs. Even in the parity calculation, retaining only first powers already fails at $25=5^2$. The two-term **integer** count first misses four at 1,105. The 398 tested products of distinct odd primes congruent to one modulo four as a product split into 141 with a new pair term and 257 without. For such an input $N=pq$, a new pair term means both primes are $1\bmod4$ and $p+q\equiv N+1\bmod8$. [All cutoffs, adjacent counts and control data](../benchmarks/wedge-parity-support.json)

The first omissions can also be located without enumerating cutoffs. A nonzero term of order $k$ requires $k$ distinct prime divisors that are one modulo four. The smallest such primes are 5, 13 and 17. The first-order count is exactly the integer $W(D)$ if and only if $D<65$, and the two-term count is exact if and only if $D<1{,}105$, under Jacobi's identity. At each threshold the new contribution is positive. All later surplus contributions are nonnegative, so equality never returns. [Sharp thresholds and persistence](../PrimeFactors/WedgeFirstOmissions.lean)

## The work of reading the bit

At $D=65{,}536$ the two sums gave $F=9{,}790$ and $U=6{,}348$. The resulting $22{,}486$ and the geometric count $25{,}514$ both leave two modulo four. Computing the pair term directly evaluated 2,697 prime-power products with 5,394 integer square roots. The direct geometric count took 181 row square roots. Both use the public cutoff. The prime-based calculation also built a dense prime table, with 123,951 sieve writes and 65,536 prefix additions. These are operation counts from the same control. [Reproducible comparison](../experiments/wedge_parity_support.py)

For the single-prime term, reversing the order of summation trades a list of primes for values of $\pi_1(x)$, the number of primes up to $x$ congruent to one modulo four. At exponent $j$ the arguments are the integer $j$-th roots of $D/t^2$ and of $(D/2)/t^2$. For each scale, at most $2T+1$ different arguments occur whenever $D<(T+1)^{j+2}$. Both scales together contribute less than $4\sqrt D$ **in integer mass** across all exponents $j\ge3$. Such a bound does not determine their parity. [Grouped forward count](../PrimeFactors/WedgeParitySupport.lean) · [Bound for higher prime powers](../PrimeFactors/WedgePrimePowerTail.lean)

## Can the same counts be read in reverse?

Yes. Write $T(D)$ for the number of positive prime powers $p^i\le D$ with $p\equiv1\bmod4$. Sum $W(\lfloor D/n\rfloor)$ modulo two over $n=t^2$ and $n=2t^2$ for all positive odd **squarefree** $t$ with $n\le D$. This gives $T(D)\bmod2$ under the same Jacobi premise. Equal quotient arguments cancel in pairs. At 323 the seven surviving cutoffs are 2, 3, 12, 17, 35, 161 and 323. The cutoff 1 occurs four times and 6 occurs twice. [Squarefree inverse](../PrimeFactors/WedgeParityInverse.lean) · [Connection to the disk count](../PrimeFactors/WedgePrimePowerReadout.lean) · [Checked seven-cutoff calculation](../PrimeFactors/WedgeInverseQueryCost.lean)

To recover $\pi_1(D)\bmod2$, apply the ordinary Möbius inversion on exponents. Add $T(\lfloor D^{1/e}\rfloor)$ modulo two over squarefree positive $e\le\lfloor\log_5D\rfloor$. Below $2^{2048}$ there are at most 78 eligible exponents below 128, including $e=1$ which asks for a full-size reading. Every root for $e\ge128$ is below 65,536. Computing one $T(D)$ from circles takes at most $3\cdot2^{683}$ distinct wedge arguments at this size under the proved grouping. Deciding their weights also requires counts of odd squarefree integers in explicit intervals. Neither this upper bound nor the inverse identity provides a practical factor search. [Exponent inversion and numerical thresholds](../PrimeFactors/PrimePowerPrefixInverse.lean) · [Quotient intervals and their costs](../PrimeFactors/WedgeInverseQueryCost.lean)
