# When do the first ranks cover the most partners?

Fix the smaller prime $p$ and ask where the other factor $q$ can lie. In the 3:2 search, each possible rank of $3p+2q$ corresponds to up to two intervals of $q$, one on each side of $3p/2$. If the allowed interval contains that center, the **first $B$ ranks cover the greatest total length** among any $B$ distinct ranks. This holds even if one side of the allowed interval is much shorter than the other. Along each side the successive intervals shrink, and the boundary can cut short only the last one it reaches. [Clipped interval theorem](../PrimeFactors/FixedRatioCenteredClip.lean)

For $b$-bit factors put $X=2^{b-1}$. Both factors must be in $[X,2X)$, the smaller must come first, and their product must be at least $2X^2$ to have $2b$ bits. For $X\le p<2X$ and a symmetric band about 3:2, the center itself satisfies all of those constraints exactly when $4X^2\le3p^2$ and $3p<4X$. In particular it is present throughout the interior population used for our 2,048-bit rank estimates. The result compares continuous lengths. Prime partners can be distributed unevenly across those lengths. [Exact eligibility condition and full-size specialization](../PrimeFactors/FixedRatioCenteredClip.lean)

## A longer interval with fewer primes

Take $p=83$, require two 7-bit factors and a 14-bit product, and restrict the ratio to the lower half of the radius-$1/4$ band, from $5/4$ to $3/2$. The admissible real interval is $[103.75,124.5]$, including the stationary center 124.5. Rank 1 covers at least 13 units of length and contains **one prime**. Rank 2 covers at most 7.25 units and contains **two primes**. We selected $p$ by searching the small prime anchors in increasing order for a reversal of this kind. [Area bounds and complete prime census](../PrimeFactors/FixedRatioClippedPrimeExample.lean)

| Product | Prime factors | First candidate | Genuine sum | Rank |
| ---: | --- | ---: | ---: | ---: |
| 9,379 | 83 × 113 | 475 | 475 | 1 |
| 8,881 | 83 × 107 | 462 | 463 | 2 |
| 9,047 | 83 × 109 | 466 | 467 | 2 |

## When the first rank covers nothing

With $p=4,637$ and the full symmetric radius-$1/16$ band, requiring a 26-bit product of 13-bit primes pushes the entire partner interval above the center. Every real point in that interval has **rank 6**. Its only prime partners are 7,237 and 7,243. They give 33,557,969 and 33,585,791. This was the first prime-containing interval found wholly in a later rank when searching increasing bit widths from 10 and increasing prime anchors. Lean checks the complete interval, both primes and both ranks. The baseline benchmark finds 83 by trial division on the three 14-bit products and uses 145 Fermat checks on each 26-bit product. [Boundary example](../PrimeFactors/FixedRatioClippedMenu.lean) · [Benchmark fixtures](../benchmarks/cases.json)

## How much do the leading product bits tell us?

A list may now depend on the smaller prime and the leading **501 bits** of $N$. Even with that information, a list of 65,536 positions reaches fewer than **one in $2^{499}$** eligible products in either fixed band. In the narrow band this also holds through 502 bits. For fixed $p$, products whose genuine sum appears in the search span at most two distinct prefixes at these precisions. At 512 leading bits the corresponding upper counts are 573 and 1,715. These upper bounds use published unconditional prime estimates as explicit premises for the final frequency inequality. [Prefix counts and arbitrary selections](../PrimeFactors/FixedRatioPrefixMenus.lean)

Even an approximate prediction has a quantified limit if we restrict attention to products **inside** the band. Given $p$ and the leading 503 bits in the narrow band, any 64 integer guesses still miss the genuine raw rank by at least 97 positions on more than one in 700 directly covered products. With 501 bits in the wider band, any 256 guesses miss by at least 257 positions on more than one in 1,050. On one side of the center many partner intervals have identical leading bits. A guess can come close to at most two adjacent intervals in the specified range. The counts use the same RH-dependent mean-square estimate and unconditional prime estimates as the rank distribution. [Rank spacing](../PrimeFactors/FixedRatioListPacking.lean) · [Prime counts and error fractions](../PrimeFactors/FixedRatioListPrediction.lean) · [Source of the population assumptions](how-long-before-the-three-to-two-sum-appears.md)
