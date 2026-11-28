# Can the product bits predict the ratio of its primes?

A sufficiently narrow interval for the hidden ratio $q/p$ leaves at most three reduced Lehman allocations to check. Can the product itself supply an interval that narrow? Suppose a predictor reads the first **683 bits** and the last **512 bits** of $N$, then looks up any interval of width $2^{-683}$. Across all eligible prime pairs, it succeeds on **fewer than one in $2^{487}$**. The lookup table can be arbitrarily large, its entries can be arbitrary real numbers, and they may be chosen with knowledge of the whole population. [Three-allocation theorem](how-precise-must-a-factor-ratio-be.md) · [Joint-word proof](../PrimeFactors/QuotientStripJointWordAdvice.lean)

The population here consists of **actual** distinct 1,024-bit primes $p<q$ whose product has exactly 2,048 bits, each pair counted once. A prediction succeeds when its closed interval contains $q/p$. We study this particular way to locate the ratio. Other factoring methods can succeed without producing such an interval.

| Information or formula permitted | Upper bound on the fraction of successes |
|---|---:|
| Up to 341 trailing product bits | $<2^{-667}$ |
| Up to 512 trailing bits | $<2^{-610}$ |
| Up to 1,024 trailing bits | $<2^{-226}$ |
| Up to 1,280 trailing bits | $<2^{-34}$ |
| Up to 683 leading and 341 trailing bits, read jointly | $<2^{-658}$ |
| Up to 683 leading and 512 trailing bits, read jointly | $<2^{-487}$ |
| Up to 341 trailing bits select a rational function of the **whole** product, degree limit $2^{28}$ | $<2^{-635}$ |
| Up to 512 trailing bits select such a rational function | $<2^{-579}$ |
| Up to 1,024 trailing bits select such a rational function | $<2^{-195}$ |
| Up to 1,280 trailing bits select such a rational function | $<1/8$ |

The leading-bit count includes the fixed leading one. For the formula rows, each suffix gets its own numerator and denominator polynomials with arbitrary real coefficients. Each degree is at most $2^{28}$, and a zero denominator counts as a miss. These bounds use an unconditional finite count of eligible primes. The 512-bit row originally gave $<2^{-464}$ by fixing one prime at a time. Counting both primes together strengthens it. [Suffix counts](../PrimeFactors/QuotientStripLowWordAdvice.lean) · [Joint counts](../PrimeFactors/QuotientStripJointWordAdvice.lean) · [Whole-product counting proof](how-many-factor-ratios-can-one-formula-locate.md)

## Why so little of the population fits

Fix the smaller prime $p$. With the interval position fixed, the allowed larger primes $q$ lie in an interval of length $p\,2^{-683}<2^{341}$. Partners that agree modulo $2^{341}$ are therefore distinguishable only by leaving this interval. If the predictor reads up to 341 low product bits, two such partners give it the same word and the same prediction. At most one can succeed. There are only $2^{340}$ odd partner residues. Reading up to 512 bits increases the latter count to $2^{511}$. Summing over $p$ and applying the prime-population bound gives the 341-bit result and an initial 512-bit bound of $<2^{-496}$. The stronger lookup bounds in the table count both coordinates together and use a constant function for each ending. [Finite injection and sharper constants](../PrimeFactors/QuotientStripLowWordAdvice.lean)

Leading bits require a different count. When two successful products agree on 683 leading bits their difference is less than $2^{1365}$. Agreement of their ratios within $2^{-683}$ also bounds the difference of their smaller factors. The identity $N=p^2(q/p)$ forces that difference to be less than $2^{342}$. Encoding the product words and the smaller odd prime modulo $2^{342}$ then determines a successful pair uniquely. For fewer leading bits the same argument may refine the observed word before counting. [Spacing and injectivity](../PrimeFactors/QuotientStripJointWordAdvice.lean)

For a formula that increases with $N$, hold $q$ fixed. Increasing $p$ raises $N$ while the true ratio falls. Two successful inputs on that piece, with matching product suffixes, must have smaller primes less than $2^{341}$ apart. On a decreasing piece, hold $p$ fixed and vary $q$. The numerator and denominator of a rational function of degree at most $d$ have at most $6d+1$ monotonicity pieces under the repository's partition, with poles excluded. The counting proof handles a different choice of pieces and directions for every suffix. [Separation and counting](../PrimeFactors/QuotientStripRatioPredictor.lean) · [Polynomial partition](../PrimeFactors/RationalPredictionTurns.lean)

## What one fixed guess achieves

Among the $2^{683}$ equal bins covering $[1,2]$, a best fixed bin succeeds on at least one in $2^{683}$ eligible pairs. The counting proof does not identify its index. The explicit guess $[1,1+2^{-683}]$ succeeds on more than one in $24\cdot2^{683}$ pairs. To see why this particular bin works, group sufficiently large 1,024-bit primes into short intervals. Two primes from the same group have the required ratio, and the chosen lower cutoff ensures their product has 2,048 bits. Taken together with the unrounded suffix bound, every table on at most 341 trailing bits covers fewer than 41,056 times as many pairs as a single best fixed bin. [Fixed-bin and explicit lower bounds](../PrimeFactors/QuotientStripRatioBaseline.lean)

## What fitting the table looks like on small products

The experiment exhausts the 228,713 distinct pairs of 14-bit primes with a 28-bit product. It fits one interval center per observed product word. At the product-specific width $1/\lfloor\sqrt[3]{N}\rfloor$, reading both end bytes raised the best full-sample count to 23,162. A separate fit used only four fifths of the products. On the held-out fifth the two-byte table covered 170 of 45,947. The same deterministic fifth is used in every row. [Experimental design and tie rules](../experiments/quotient_strip_ratio_advice.py) · [Raw counts](../benchmarks/quotient-strip-ratio-advice.json)

| Bits supplied | Best fit using all 228,713 labels | Fit on training data, scored on 45,947 held-out products |
|---|---:|---:|
| None | 1,299 | 249 |
| High byte | 3,096 | 331 |
| Low byte | 2,663 | 309 |
| Both bytes | 23,162 | 170 |

At the same fixed width $1/512$, the best aligned bins for both bytes covered 20,739 products and freely placed intervals covered 23,665. Their held-out counts were 209 and 203. Using the entire product as a lookup key fits every training example, and every held-out key is then unseen. The implementation applies its training-only fallback to those inputs. Reproduce the 14-bit census with `python3 -m experiments.quotient_strip_ratio_advice --extended`. [Full evidence](../benchmarks/quotient-strip-ratio-advice.json)
