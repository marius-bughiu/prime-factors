# How long before the 3:2 sum appears?

For two unknown primes $p<q$ with a 2,048-bit product, the fixed 3:2 search lists possible values of $3p+2q$ in increasing order. Call the position of the true value its **rank**. Rank 1 means the first square test succeeds. We count every integer in the list, before skipping even numbers or applying other arithmetic tests.

Among products whose factors actually lie in the narrow ratio band, the **mean rank exceeds 453**. Widening that band by a factor of three raises the proved lower bound to **3,791**. Across *all* eligible products, even choosing 65,536 positions anywhere in the narrow search reaches fewer than **one in $2^{499}$** using published unconditional prime estimates. Here the same positions must be used for all partners of a given smaller prime. The mean answers how long covered inputs take. The second figure includes all the inputs whose factors lie elsewhere. [Mean-rank proof](../PrimeFactors/FixedRatioRankAverage.lean) · [Arbitrary-list frequency and assumptions](../PrimeFactors/FixedRatioMenuPrimeSpacing.lean)

## Which ranks actually occur at full size?

The narrow and wider bands allow $q/p$ to differ from $3/2$ by $5/2^{505}$ and $15/2^{505}$ respectively. The counts below are for distinct products of two 1,024-bit primes. They use one published mean-square estimate under RH and an unconditional estimate for the supply of smaller primes. The bounds on rank within a specified partner interval follow from algebra.

| Where the first genuine sum occurs | Distinct 2,048-bit products guaranteed | Bands |
| --- | ---: | --- |
| Exactly 1 | More than $2^{1511}$ | Both |
| 1 through 586 | More than $2^{1516}$ | Both |
| 51,201 through 84,261 | More than $2^{1517}$ | Both |
| 524,289 through 758,346 | More than $2^{1518}$ | Wider |

The first row is included in the second. The middle and outer rows count separate products. For every eligible product the square test in either band can succeed only at the genuine sum. Thus a late rank represents actual failed square tests before that sum when enumerating consecutive integers. [Rank counts and distinct products](../PrimeFactors/FixedRatioRankPopulation.lean) · [All possible square hits](../PrimeFactors/FixedRatioSquareOccurrences.lean)

The reason some partners appear late can be written exactly. Before rounding, the excess of the true sum over the start of the list satisfies
$$
3p+2q-\sqrt{24pq}=2\bigl(\sqrt q-\sqrt{3p/2}\bigr)^2.
$$
The farther $q$ moves from $3p/2$, the more integers come before the true sum. Around each of many smaller primes we use 2,305 translated intervals of possible partners. A single RH-dependent mean-square estimate guarantees at least $2^{501}$ partners in **every** interval for more than $2^{1009}$ of those first primes. Neighboring intervals share no partners. Summing their rank contributions on the two sides gives the mean bounds above. The denominator counts all directly covered pairs using published unconditional estimates. Lean takes the analytic inequalities as explicit inputs. [Translated intervals](../PrimeFactors/FixedRatioShiftedPrimeSlabs.lean) · [Disjoint counts](../PrimeFactors/FixedRatioShiftedCounts.lean) · [Rank geometry](../PrimeFactors/FixedRatioRankGeometry.lean) · [Covered denominator](../PrimeFactors/FixedRatioCoveredDenominator.lean) · [Cully-Hugill and Dudek](https://arxiv.org/abs/2206.00433) · [Broadbent et al., Table 14](https://arxiv.org/pdf/2002.11068v2#page=31) · [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708)

## Can the leading bits predict the stopping point?

In the narrow band, any numerical prediction from the **leading 503 product bits** misses the rank by at least **24,430** on more than **one in 700 covered inputs**. In the wider band, a prediction from the **leading 501 bits** misses by at least **257,463** on more than **one in 1,050 covered inputs**. These fractions use the same mean-square and unconditional prime estimates as the mean-rank result. They concern rules restricted to the stated bits. [Prediction and error bounds](../PrimeFactors/FixedRatioPrefixPrediction.lean)

For a fixed smaller prime $p$, the products on one side of $3p/2$ stay in the same leading-bit block. Some of the prime partners on that side give early ranks and others give late ones. The construction proves the prediction bound even if the rule also receives $p$ alongside those leading bits. [Shared leading bits](../PrimeFactors/FixedRatioProductPrefix.lean)

Here is a 32-bit example with radius $1/16$. Both products begin with the same five bits, `10001`, and have the same smaller prime. Their sixth bits differ.

| Product | Prime factors | First possible integer | True sum | Rank |
| ---: | --- | ---: | ---: | ---: |
| 2,401,060,117 | 40,009 × 60,013 | 240,053 | 240,053 | 1 |
| 2,340,966,599 | 40,009 × 58,511 | 237,030 | 237,049 | 20 |

We selected these examples by starting with a prime near 40,000 and scanning its possible partners downward from $3p/2$. Lean verifies the products, primality, common prefix and ranks. The ordinary Fermat benchmark takes 1,011 and 877 checks respectively using its own sequence of midpoints. [Exact example](../PrimeFactors/FixedRatioPrefixExample.lean) · [Benchmark inputs](../benchmarks/cases.json)

## How much can skipping ahead cover?

Allow a different list of at most $s^2$ ranks for each smaller prime, fixed across its possible partners. Even with this freedom, the elementary upper bound on the share reached is $s/2^{494}$ for $1\le s\le 2^{500}$ in the specified bands. At 65,536 arbitrary choices this is below one in $2^{486}$. The proof includes the second quadratic root when it puts the genuine sum in the tested interval. A rule that uses more information from the entire product may select a different list for each partner. [Arbitrary-list scope and proof](../PrimeFactors/FixedRatioMenuSpacing.lean)

With the Table 14 and Brun–Titchmarsh estimates, the upper bound for an arbitrary list improves to $s/2^{507}$. In particular, skipping ahead to a single preferred rank still reaches fewer than one in $2^{507}$ eligible pairs. Choosing any 65,536 ranks reaches fewer than one in $2^{499}$. The positions may depend on the smaller prime. [Prime count for an arbitrary list](../PrimeFactors/FixedRatioMenuPrimeSpacing.lean)

Which list of ranks covers the greatest length if we allow the partner to be any real number $q\ge 0$? For each natural $p$, the first $B$ ranks are optimal among **all** lists of $B$ ranks. A single rank corresponds to at most two intervals of possible $q$. Their combined length decreases as the rank increases, even after the lower interval reaches zero. The exact maximum is $2\sqrt{3pB}$ for $B\le 3p$ and $(3p+B)/2+\sqrt{3pB}$ for $B\ge 3p$. This compares lengths before restriction to primes, bit widths or the ratio band. The question of which list covers the most actual prime products is separate. [Exact continuous optimum](../PrimeFactors/FixedRatioMenuLength.lean)

The later counts also account for the cheap divisibility screens and lists of positions selected from a product prefix. On one certified full-size example the powers of 2 and 3 leave 10,176 checks. At most two product prefixes occur for each relevant smaller prime at 501-bit precision. [Counts after screening](which-three-to-two-sums-survive-small-prime-tests.md) · [Prefix-dependent ranks and the effect of clipping](when-the-first-ranks-cover-the-most-partners.md)
