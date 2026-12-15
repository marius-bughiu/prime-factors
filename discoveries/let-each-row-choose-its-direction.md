# Let each row choose which way to search

Imagine a numbered strip with positions 0 through 350. We can describe position 232 by counting 118 places back from the right. One of those descriptions can put the answer in a smaller set of remainders. We can choose the useful direction from the product and the current search row, before we know the position.

For two distinct 1,024-bit primes with a 2,048-bit product, choosing the direction separately on each row lowers the [previous two-list budget](which-weights-can-the-search-return.md) by **7.46%**. The resulting bound is about $2^{403.15}$ entries and the search remains impractical. We obtained both factors of all 64 small products in the [same comparison set](hexagonal-tilted-weights.md#a-reproducible-small-comparison), with 14.16% fewer direct gcd comparisons.

## A row that needs a second choice

On the public input $N=2,605,801,920,100,037$ we used $P=2^{26}$, $m=385$ and tests at 11 and 7. A merged row has weights $a=t=110$, bottom $C=10,405,687,380$ and last index 350. We would like to use 11 to choose the direction, but 11 divides the first weight. Move on to 7. Here $48C$ leaves remainder 3, a nonsquare. Reverse the row.

The public shift is 33. The search found a match at 151, so the original position is $350-(151-33)=232$. The gcd returned $N$ and the usual quadratic recovered the factors. They satisfy

$$
110(50,500,001+51,600,037)=10,405,687,380+24\cdot385^2\cdot232.
$$

Of the 100 merged rows, 80 used 11 to choose the direction, 20 used 7, and 62 reversed. We used 291 shared powers and 120 row powers, giving 34,920 comparisons. The earlier version used 339 and 120, or 40,680 comparisons. The benchmark independently certifies primality and the product.

## Reflect once, across every test

Start with the [six-sided weights](hexagonal-tilted-weights.md). Write $L=24m^2$, $D=2H-2$ and $ap+tq=C+Li$, where $0\le i\le D$. For a selected prime $r\mid m$ with $r\nmid a$, put $\delta=(C^2-4atN)/m^2$ and $b=(48C)^{-1}\bmod r$. The [local square relation](../PrimeFactors/TiltedResidues.lean) gives $i+\delta b=by^2\bmod r$ for some $y$.

The [earlier reflection argument](reflected-image-sieve.md) used a chosen prime where $-1$ is a nonsquare. We let that prime depend on which tests still work. Try the primes congruent to 3 modulo 4 in descending order and take the first that does not divide $a$. Call it the pivot. Reverse precisely when $b$ at the pivot is a nonsquare. If there is no pivot, keep the original direction.

Let $(\sigma,h)$ be $(1,0)$ in the original direction and $(-1,D)$ in reverse. Use this same pair for **every** prime in the row. At each usable prime add the shift

$$
Z_r=\sigma\delta b-h+\eta_r,\qquad
\eta_r=\begin{cases}0&\sigma b\text{ is a square},\\1&\text{otherwise}.\end{cases}
$$

The translated position $\sigma i+h+Z_r$ is $\sigma b y^2+\eta_r$. At the pivot it belongs to the squares including zero. At each other usable prime it lies in the ordinary union of the squares and the translate by one of the nonsquares with zero included. Leave failed digits unrestricted. Combine the shifts by CRT into $0\le Z<M$, where $M$ is the product of the selected primes.

For a starting unit $u$, put $v=u^L$ and $g=u^{a+tN-C}$. A collision $v^i=g$ modulo a factor is equivalent to $v^{\sigma i+h+Z}=g^\sigma v^{h+Z}$. Only one giant per scheduled block is needed. The shifted index is still below $D+M$, so the [existing order check](letting-either-factor-come-first.md) suffices. Decode a match at position $x$ by $i=\sigma(x-h-Z)$. For quadratic recovery reject padded positions outside the original range. [Lean checks the local shift, square at the pivot, collision and decoding](../PrimeFactors/TiltedPivot.lean).

## A shared table without knowing the row

The table builder sees the digits of a candidate position, without knowing which tests a later row might lose. Scan the selected primes in order with the following rule.

1. At a prime congruent to 1 modulo 4, count one miss if the digit is outside the ordinary union.
2. While looking for a pivot, a prime congruent to 3 modulo 4 needs a square. If its digit is a square, stop looking for a pivot. Otherwise count one miss and keep looking.
3. After the first such square, use the ordinary union for all remaining primes.

For a true match, every eligible prime before the row's pivot has failed. A failed digit may happen to be a square, which only relaxes the later requirements. If the scan reaches the row's actual pivot, it sees a square there. Thus the score never exceeds the number of failed tests on the row. This also covers a row with no pivot. [Lean proves both score inequalities, coverage by the nested table, and the counting recurrences](../PrimeFactors/TiltedPivotScores.lean).

Let $O$ count suffix tuples by ordinary misses and $A$ count them while still looking for a pivot. Both polynomials start at 1 on the empty suffix. Write $u_r=(3r+\chi_r(-1))/4$ for the ordinary local union size. Prepending a prime multiplies $O$ by $u_r+(r-u_r)X$. It does the same to $A$ for a prime congruent to 1 modulo 4. For a prime congruent to 3 modulo 4 the new value of $A$ is

$$
\frac{r+1}{2}O+\frac{r-1}{2}X A .
$$

At 11 and 7 the ordinary counts for scores 0, 1 and 2 are $(40,31,6)$. The adaptive counts are $(30,32,15)$. With widths $(6,3,1)$ these give the 339 and 291 entries above.

## Why the largest eligible prime goes first

Consider adjacent eligible primes $4a+3\ge4b+3$ and any nonincreasing width function $w$. For a fixed suffix and previously incurred cost, let $t$ be the resulting score if the suffix uses ordinary misses. When the scan is still looking for a pivot, trying the larger prime first saves exactly

$$
2(a-b)\bigl(w(t)-w(t+1)\bigr).
$$

The cases where both digits are nonsquares cancel. If the scan has already found a square, either order gives the same cost. [Lean checks the exchange identity and its sum](../PrimeFactors/TiltedPivotExchange.lean). Sorting the eligible primes in descending order therefore minimizes this table count among fixed priority orders, for any of the schedules considered here. This conclusion concerns this rule for choosing a pivot.

## What was counted

The 56 selected primes are 19 through 307. The initial remainder traversal, weights, [bounds on rows losing tests](which-weights-can-the-search-return.md) and 5,083,610 periods are unchanged. The table still uses the [nested schedule](shorter-prefixes-for-rare-rows.md). We recomputed its block sizes for each policy.

| Policy | Base-two logarithm of both lists |
| --- | ---: |
| No reflection | 403.264341 |
| Reflect at 307 whenever usable | 403.172767 |
| Reflect at the largest usable eligible prime | 403.152524 |
| Adaptive result rounded up for 15 groups | 403.152525 |

[Lean checks the group sizes for the shared table](../PrimeFactors/TiltedPivotBudget.lean) by evaluating the two counting polynomials at $B=2^{390}$. The total number of tuples is below $B-1$. Taking a remainder modulo $B^k$ keeps exactly the terms below degree $k$. Taking the result modulo $B-1$ adds their coefficients without wraparound. The kernel checks these group counts and the arithmetic for both lists. The estimates for how many rows lose tests still rely on the earlier paper argument and integer calculation.

The extra work per row is finding the first eligible working test and choosing one sign. The square table and modular inverse are already used for translation. The sign can be incorporated directly into the exponent. The [generator](../experiments/tilted_pivot.py) carries the score and one Boolean while traversing the CRT digits. With all primes at least 19 it visits fewer than $19M/18$ digit edges, then emits only the required prefix per residue. About $2^{402.56}$ starting rows, setup, comparisons and recovery still have to be paid for. The combined table bound is 12.34 times smaller than the [original folded estimate](tilting-the-factor-sum.md). No full-scale timing is inferred.

Run **python3 -m experiments.tilted_pivot_budget** for the [integer calculation and replays](../experiments/tilted_pivot_budget.py). On the 64 small products both versions used 29,568 order checks and 8,812 row entries. The shared tables together fell from 21,696 to 18,624 entries, and direct comparisons from 2,987,268 to 2,564,292. [Tests](../tests/test_tilted_pivot.py) also enumerate all local sign and failure choices for primes 19, 11, 7 and 5. All 24 priority orders agree with the score as the minimum failure count in this unrestricted local model. The actual row generator need not realize every local pattern.
