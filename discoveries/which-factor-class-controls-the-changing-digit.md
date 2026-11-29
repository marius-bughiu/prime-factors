# Which factor class controls the first changing digit?

At $N=33$, the quadratic reading for discriminant $-132$ changes from $4$ at order zero to $-3212$ at order $-2$. The difference $-3216$ is divisible by 16 and its quotient is odd. Both prime factors, $3$ and $11$, equal 3 modulo eight. For any two distinct odd primes with the same remainder modulo eight, that remainder determines the first potentially changing binary digit, at every starting order and for both quadratic readings. [Prime-class slope theorem](../PrimeFactors/EvenMomentSlope.lean) · [Exact readings and residue tables](../benchmarks/even-moment-prime-slope.json)

Let $N=pq\equiv1\pmod8$. The two primes have the same remainder because every odd class modulo eight is its own inverse. Write $F(t)=L(-2t,\chi_{-4N})$ or $F(t)=L(-2t,\chi_{-8N})$. Here $t$ is the **half-order**, so successive indices refer to orders $0,-2,-4,\ldots$. At distinct indices $a<t$, write $s=v_2(t-a)$ for the number of factors of two in the index difference. Lean proves the following congruence for the finite Bernoulli readings identified with these special values. [Finite theorem](../PrimeFactors/EvenMomentSlope.lean) · [Special-value interpretation](which-bits-repeat-across-even-orders.md)

| Common remainder of the two primes | Change from index $a$ to index $t$, modulo $2^{s+5}$ | Consequence |
| --- | --- | --- |
| 3 or 5 | $2^{s+4}$ | Exactly $s+4$ factors of two divide the difference. |
| 1 or 7 | $0$ | At least $s+5$ factors of two divide the difference. |

In particular, either individual difference $F(1)-F(0)$ modulo 32 answers whether 2 has a square root modulo $N$. A difference of 16 gives the classes 3 or 5 and no square root. A difference of zero gives the classes 1 or 7 and a square root. Obtaining these values for a supplied product still requires an independent calculation. [Supplementary square criterion](../PrimeFactors/DyadicSquareDecisionReadout.lean) · [Cost of acquiring the initial readings](rounding-seven-readings-with-the-odd-theta-series.md)

## A permutation visible in one reading

For a fixed product and branch, set $H(t)=(F(t)-F(0))/16$. In classes 3 and 5, the exact valuation gives $v_2(H(t)-H(a))=v_2(t-a)$. Thus the outputs coincide modulo $2^k$ precisely when the inputs do. Every $H(t)\bmod 2^k$ depends only on $t\bmod 2^k$, and its $2^k$ possible input classes have distinct outputs. It follows that each residue occurs exactly once. In classes 1 and 7, all the normalized outputs are even. [Slope at arbitrary steps](../PrimeFactors/EvenMomentSlope.lean)

At $N=33$ the $-132$ branch runs through all sixteen residues in this order as $t$ goes from 0 to 15.

```
0  7  6  13  12  3  2  9  8  15  14  5  4  11  10  1
```

The first step is 7. At index two the output is 6, whereas doubling 7 would give 14. The permutation property specifies which pairs of inputs stay distinguishable even when the map is nonlinear. Both branches at 33 have also been checked independently at the first seven indices with certified Gaussian intervals. [Bounded arithmetic replay](../experiments/even_moment_prime_slope.py) · [Independent intervals](../benchmarks/smoothed-even-moment-intervals.json)

A second test uses the measured first step. The reflected character sums make the error in the linear prediction $(t-a)(F(1)-F(0))$ divisible by $2^{s+6}$. If the first difference is 32 modulo 64, the exact valuation is therefore $s+5$ at every start and every spacing; dividing by 32 gives a permutation at every binary precision. This explains why the single first step at 697 suffices to predict that valuation for all later steps on both branches. The normalized *values* can still vary. [Reflected slope and measured permutation](../PrimeFactors/EvenMomentSlope.lean) · [First-step controls](../benchmarks/even-moment-prime-slope.json)

## What the small census checked

For each of the four remainders, take its three smallest odd primes and all three distinct unordered pairs. The 12 resulting products are selected by this rule before computing the readings. The replay forms the native character from the product alone and computes integer values from rational Bernoulli numbers and signed power sums. It checks every pair of half-orders from 0 through 32, for both conductors. All **12,672** differences passed, including both zero and nonzero starting orders and steps with an odd factor greater than one. In the six products with remainder 3 or 5, the normalized residues formed permutations at moduli 2, 4, 8, 16 and 32 on each branch. Computing the census readings involved 41,448 odd native positions and 2,486,640 multiplications for powers on positions with nonzero character. [Exact counts and selected prime pairs](../benchmarks/even-moment-prime-slope.json)

The remaining classes do not have one universal surplus beyond the table’s lower bound. For $697=17\cdot41$ the changes at every tested pair on both branches have valuation $s+5$. At $2993=41\cdot73$ the tested changes have valuation $s+6$ for $-4N$ and $s+8$ for $-8N$. Even at a fixed product and spacing the valuation can change. In the separately selected control $3281=17\cdot193$, the $-8N$ branch gives valuations 12 and 11 for the adjacent steps from indices 0 to 1 and 1 to 2. These three products all have common remainder one. [Census and separate control](../benchmarks/even-moment-prime-slope.json)
