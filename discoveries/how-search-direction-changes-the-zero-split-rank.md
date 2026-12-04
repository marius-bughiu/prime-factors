# How search direction changes the zero-split rank

On a constructed 2,048-bit semiprime, the true factor sum takes zero binary splits to represent. Among the candidates compatible with every power-of-two modulus, its position in increasing order is an **818-bit integer**. Starting from the upper bound supplied by the two factor widths gives the correct candidate on the first square test. Both results use the same product. [Checked factorization](https://marius-bughiu.github.io/prime-factors/proofs/binary-split-rank-crossed-2048.lean) · [Reproducible comparison](../experiments/binary_split_rank_block.py)

## What the public bits distinguish

Write $m=N-1$ and reserve one unit. A proposed residual $r$ costs $v_2\binom mr$ splits. At zero cost, its one-bits must all occur in $m$. For a balanced odd semiprime the successful residual is $p+q-2$, and the public search also requires $r\equiv m\pmod4$. [Exact cost and uniqueness](../PrimeFactors/BinarySplitSquare.lean)

Suppose $N\equiv-1\pmod{2^{h+2}}$. The low bits of $m$ end in $h$ ones followed by $10$. In any feasible aligned block of length $2^{h+2}$, all $2^h$ residuals congruent to 2 modulo 4 have **exactly the same split cost**. Changing an eligible low digit from zero to one transfers that bit between $r$ and $m-r$ without borrowing. A table can count or skip the block as a whole. Within an accepted block every position passes the cost test. At $N\equiv7\pmod8$, exactly half of those residuals also pass the full modular sum-and-product test at every precision $2^e$ with $e\ge3$. They all have $r\equiv6\pmod8$. [Block cardinality, rank and modular feasibility](../PrimeFactors/BinarySplitRankBlock.lean) · [Prime-power sum classes](../PrimeFactors/PrimePowerSumFilter.lean)

## The same product from each end

We deliberately crossed the previously certified primes $2^{1024}-2^{718}+1$ and $2^{1024}-2^{924}-2^{719}-2^{657}-1$ after examining existing fixtures for long runs of low bits. Their product is $-1$ and their true residual is $-2$ modulo $2^{657}$. The balanced interval contains the entire block ending at that residual. Its $2^{654}$ dyadically eligible candidates all pass at budget zero. [First source fixture](../benchmarks/signed-trinomial-products.json) · [Second source fixture](../benchmarks/sparse-complement-positions.json)

| Candidate order, with the full dyadic residue condition | Zero splits | Fermat with matching endpoints and congruence |
| --- | ---: | ---: |
| Increasing from the balanced lower endpoint | 818-bit rank | 820-bit rank |
| Decreasing from the width-based upper endpoint | 1 | 616-bit rank |

The ranks count exact candidate square tests through recovery. For the long scans we computed the counts without running those square tests. Counting submasks below a bound takes one pass over its bits. The independent borrow table agrees on both the full interval and the first-hit rank with the modulo-four constraint. In the shorter, 26-bit example $39,319,039=5,119\cdot7,681$, we tested every surviving candidate. The increasing pair of ranks is 33 and 33. The decreasing pair is 1 and 24. [Rank counter and exhaustive control](../experiments/binary_split_rank_block.py)

For factors at most $M=2^{1024}-1$, a public upper bound on the residual is $U=M+\lfloor N/M\rfloor-2$. Its excess over the true residual equals $\lfloor(M-p)(M-q)/M\rfloor$. On the large example this excess has 619 bits, so $U$ is in the block immediately above the true one. The upper block costs 62 splits, and the preceding block costs zero. Its final admissible residual is therefore the greatest zero-cost candidate below $U$. The one-trial calculation uses the width-bound division, finds the greatest submask at or below that bound, and takes one integer square root of the resulting midpoint discriminant. Lean independently checks the multiplication and both primality witnesses. [Upper-endpoint and greatest-candidate theorems](../PrimeFactors/BinarySplitRankBlock.lean)

## A complete small comparison

Among all 435 pairs of distinct 10-bit primes whose product has 20 bits and is 7 modulo 8, 21 have zero true split cost. Taking the greatest zero-cost residual in the same public interval left a square to test on 58 products and recovered four. One Fermat trial from the lower endpoint recovered 215, and one from the upper endpoint recovered 112. One of the four split successes was missed by both endpoint trials. These are counts of square tests and successes. Endpoint and bit calculations add separate work. [Complete census](../experiments/binary_split_rank_block.py)
