# How many composites pass all 256 tests?

The [256 public clues](how-256-public-clues-bound-the-smaller-factor.md) leave less than 1% of the starting integers on each of two 2,048-bit examples. Could almost all survivors be easy to spot as perfect squares, leaving just the prime we want?

**No.** Lean proves that each interval contains at least **$2^{726}$ different nonsquare composites** that pass every sign test and avoid multiples of 2, 3 and 5. It also proves that more than $2^{492}$ composite squares pass. These are counts of actual integers in each interval. They are compatible with the earlier upper bounds because the initial intervals are so large.

There is an important limit to the result. Every composite constructed in the proof has a divisor between 2 and 1,807. Sieving through 1,807 would remove them. We have no comparable lower bound for surviving primes, or for the work required by a different factoring method.

## How to manufacture a wrong answer

For $166,077,666,119$ the possible smaller factor lies from 316,769 through 407,526 under a 19-bit factor cap. Both 629 and 563 have Jacobi signs $(-1,+1,+1,-1,-1,+1)$ for the first six moduli 71, 151, 163, 719, 791 and 1,471. Multiplication multiplies their signs as well. Thus $629\times563=354,127$ passes all six tests. It is $17\times37\times563$, so it is composite and cannot be a square.

The [small run](../experiments/smoothed_character_limits.py) used 2,048 continued-fraction steps to select the moduli. It started with 24,202 integers and used 47,122 Jacobi evaluations, stopping at the first rejection for each integer. Of the 315 survivors, 17 were squares, 205 were other composites and 93 were prime. The control sieved primes through 407,526 to classify the answers and tested all 315 survivors by division. Only 341,017 divided the input, giving 487,007 as the other factor.

## Why this scales to the full intervals

Let $[L,H]$ be the true smaller-factor interval under the 1,024-bit cap. Use a collection of distinct primes $r$ with $2^{501}<r\le2^{502}$. They are auxiliary primes in a counting proof. We do not have to find them individually.

1. [Count the primes and scale them](../PrimeFactors/SmoothedSquareSurvivors.lean). A finite Chebyshev estimate proves that there are more than $2^{492}+2^{18}$ primes in this range. At most $256\cdot1024=2^{18}$ different primes divide any of the 256 moduli combined. Remove all of them. Split the range into 16 equal parts and choose a multiplier $m$ in each part so that $L\le(mr)^2\le H$ for every prime in that part. The multipliers are coprime to 60 and to every modulus. Lean checks the 16 interval inequalities and coprimality conditions for each input.
2. [Count pairs with identical signs](../PrimeFactors/SignCollisions.lean). Each scaled number $v_r=mr$ has one of at most $2^{256}$ possible lists of signs. No sign is zero. For $A$ scaled numbers, Cauchy–Schwarz gives at least $A^2/2^{256}$ ordered pairs with equal lists. Subtract the $A$ pairs that repeat a prime. At $A\ge2^{492}$ this still leaves at least $2^{728}-2^{492}$ ordered pairs, hence at least $2^{727}$.
3. [Count distinct products](../PrimeFactors/SmoothedCompositeSurvivors.lean). For different primes $r,s$ with matching signs, $v_rv_s$ is between $v_r^2$ and $v_s^2$, hence in $[L,H]$. Every sign is positive. Both large primes occur exactly once because the multipliers are smaller than every base prime. The product cannot be square. Its two large primes identify the original pair up to order, so dividing the ordered count by two gives at least $2^{726}$ different products.

The generator selects the first suitable multiplier in each part by checking the two endpoints and taking a gcd against 60 times the product of the moduli. The multipliers range from 931 through 1,807 on Fresh and from 797 through 1,543 on Crossed. The [archived inputs](../benchmarks/reciprocal-anchors.json) and [public clues](../benchmarks/smoothed-character-witnesses.json) are exactly those used in the upper bound. The primality of the auxiliary bases is used only in the proof of the count.

## Can we skip blocks by applying the upper bound locally?

The [current estimate](../PrimeFactors/SmoothedRowFloor.lean) for a progression uses the same error term wherever the progression begins. Every legal choice of padding for a nonempty progression requires $C\ge2$. For any $k\ge2$ of the tests, let $r_1,r_2$ be the two smallest radii in the original list. The sum over distinct ordered pairs of selected radii is at least $k(k-1)r_1r_2$. Even after normalization, the resulting estimate is at least

$$
\frac{2k(k-1)}{(1+k)^2}r_1r_2 \ \ge\ \frac49 r_1r_2.
$$

| Tests used on a block | Fresh estimate is at least | Crossed estimate is at least |
| --- | ---: | ---: |
| Any single test | $2^{499}$ | $2^{495}$ |
| Any selection of two or more | $2^{997}$ | $2^{992}$ |
| All 256 | $2^{1009}$ | $2^{1008}$ |

The table bounds the **number returned by the estimation formula**, even on a block of length one. A block can actually contain zero passing integers. This particular formula can never establish that fact. Taking the minimum of the estimate and the block length simply returns the length for short blocks. A useful next test would need to distinguish where the block begins or exploit information beyond the signs.

## Verification

Run `lake build` followed by `python3 -m experiments.smoothed_character_limits --verify`. The two downloadable Lean proofs check the interval endpoints, both population bounds, the rounding of the 256 radii and all three block estimates for each product. Replaying the original clue search is separate and uses `python3 -m experiments.smoothed_character_window --refresh`.
