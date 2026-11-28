# Which 3:2 sums survive small-prime tests?

One of our previously certified 2,048-bit products has its true weighted sum at position **30,528**. We can skip two thirds of the candidates with a divisibility test. That leaves **10,176 square checks**, including the successful one. On another certified product, the first candidate succeeds and the check count stays at one. Both products were deliberately constructed. [Exact counts on both products](../PrimeFactors/FixedRatioScreenedExamples.lean) · [How the examples were chosen](what-widening-the-three-to-two-band-buys.md)

The input is the product $N$ alone. The search tests integers $z$ in increasing order, starting at the ceiling of $\sqrt{24N}$ in these bands. The true sum $3p+2q$ makes $z^2-24N$ equal to the square $(3p-2q)^2$. A cheap preliminary test asks whether any pair of residues $x,y$ could satisfy both $xy=N$ and $3x+2y=z$ modulo the chosen number. A failed test lets us skip the integer square check.

## What powers of 2 and 3 can rule out

For $N$ coprime to 6, a label passes the residue-pair test at **every** modulus built from 2 and 3 exactly when it is coprime to 6. The two surviving remainders are 1 and 5. At a proposed sum these moduli can determine a local pair uniquely, yet larger powers still accept exactly the same labels. [Weighted pair characterization](../PrimeFactors/QuotientStripWeightPrimes.lean)

For a natural endpoint $n$, there are exactly $2\lfloor n/6\rfloor + [n\bmod 6>1]$ surviving labels below it. Subtract the counts at the two endpoints to obtain the exact work on any interval. If the genuine label occurs at raw position $R$, and $D$ square checks remain through it, then $R\le3D+1$ and $3D\le R+3$. Over uniformly chosen directly covered pairs the mean of $D$ exceeds 150 in the narrow band and 1,263 in the wider one, under the same prime estimates as the raw-rank result. The 32-bit common-prefix examples go from raw ranks 1 and 20 to 1 and 7 checks. [Exact interval count and means](../PrimeFactors/FixedRatioScreenedRank.lean) · [Worked examples](../PrimeFactors/FixedRatioScreenedExamples.lean)

## What remains when more primes are allowed

The narrow and wider bands are centered on $q/p=3/2$ and have radii $5/2^{505}$ and $15/2^{505}$. More than $2^{1517}$ covered products of two 1,024-bit primes reach their true sum at raw ranks 51,201 through 84,261 in either band. In the wider band more than $2^{1518}$ others reach it at raw ranks 524,289 through 758,346. The table follows those same groups through different screens.

| Test before checking an integer square | Middle group | Late group |
| --- | ---: | ---: |
| All powers of 2 and 3, including their products | 17,067–28,088 checks through the hit | 174,763–252,782 checks through the hit |
| Those powers and one more prime chosen separately for each product, from 5 through 1,021 | At least 6,824 checks through the hit | At least 69,904 checks through the hit |
| All joint moduli with prime divisors at most 11, at arbitrary powers | At least 352 false candidates **before** the hit | At least 3,616 false candidates **before** the hit |
| All joint moduli with prime divisors at most 13, at arbitrary powers | At least 80 false candidates **before** the hit | At least 1,360 false candidates **before** the hit |

For the single extra prime $\ell$, every block of $6\ell$ consecutive labels contains at least $\ell-1$ survivors. For simultaneous powers, the proof counts classes that keep a local solution at every precision. Among every 2,310 consecutive labels at least 16 survive all powers through 11. Adding 13 gives at least 80 per 30,030 labels. In either case a surviving false candidate has a local factor pair at every allowed modulus, while its integer discriminant fails the square test. [Single extra prime](../PrimeFactors/FixedRatioThirdPrime.lean) · [Simultaneous prime powers and false positives](../PrimeFactors/FixedRatioPersistentRanks.lean)

These screening bounds for a particular interval follow from arithmetic. The counts of how many full-size prime products occupy the two groups use the Cully-Hugill–Dudek mean-square estimate under RH and the unconditional prime-count estimate in Table 14 of Broadbent et al. The mean also uses Brun–Titchmarsh to bound the covered population. Lean treats the published estimates as explicit premises. All work figures count surviving labels for this search order. They exclude the cost of computing the screens. [Raw rank populations and assumptions](how-long-before-the-three-to-two-sum-appears.md) · [Mean-square estimate](https://arxiv.org/abs/2206.00433) · [Table 14](https://arxiv.org/pdf/2002.11068v2#page=31) · [Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708)
