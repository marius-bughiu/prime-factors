# Keep a second digit on the long parts of the table

A square divisible by 19 must be divisible by 361. The usual prime-by-prime test forgets this second digit. We can retain it at 19 and 23, while sharing one list of powers across all guesses for the unknown factors.

For the [60-prime search](skip-half-the-starting-rows-again.md) on a product of two 1,024-bit primes, this cuts the [previous combined list bound](tilted-outside.md) by **2.94%**, from about $2^{402.828475}$ to $2^{402.785366}$ entries. The saving includes the change in block sizes and the extra space for translations. The lists remain far too large to construct. This is a count of entries, with separate costs for generating and matching them.

## The second digit

Use the [usual row orientation](let-each-row-choose-its-direction.md), reversing the entire interval when the first usable prime congruent to 3 modulo 4 requires it. Write $a,t,C,i$ for the **oriented** weights, lower endpoint and index. Set $L=24m^2$. The row that covers the true factors satisfies

$$
ap+tq=C+Li,\qquad Y=(ap-tq)/m\in\mathbb Z,\qquad
\delta=(C^2-4atN)/m^2\in\mathbb Z.
$$

Squaring gives $Y^2=\delta+48Ci+24^2m^2i^2$. At any good selected prime $r\mid m$, $48C$ is invertible. Let $g=(48C)^{-1}\bmod r^2$. Then

$$
i+\delta g+\eta\equiv gY^2+\eta\pmod{r^2}.
$$

The row generator computes $g$ and $\delta$ from public data. It never needs $Y$. If $g$ is a square modulo $r$, take $\eta=0$. Otherwise take $\eta=-1$ at 19 and 23, even on rows using only the first digit. Keep the existing translation at other primes.

For a unit $Y$, the square class of $gY^2$ modulo $r$ is that of $g$. We allow every second digit over such first digits. For $r\mid Y$, only the zero lift survives. The two possible centers of the translated test are therefore 0 and $-1$. Neither center can be covered by the opposite unit class. Indeed $-1$ is a nonsquare at these primes, and 1 is a square. Using the old translation by $+1$ would hide both gains.

| Prime | Prior ordinary digits | New ordinary digits | Prior digits with every lift | New ordinary lifts | New square-only lifts |
| --- | ---: | ---: | ---: | ---: | ---: |
| 19 | 14 | 15 | 266 | 249 | 172 |
| 23 | 17 | 18 | 391 | 370 | 254 |

The new ordinary test pays for one more first digit at each prime. It removes $2(r-1)$ second digits from this larger set. At a failed prime, the row can still have **any** digit. We charge the usual single failure regardless of the precision.

## One table, several periods

Let $M$ be the original product of the 56 selected primes, $D=2H-2$ the last index and $d$ the number of failed selected primes. The following choices use $MQ$ as the period, $c$ as the number of blocks and $Mw$ as the block width. Each listed factor of $Q$ is one extra digit. A factor of 17 activates the [outside shift](tilted-outside.md), excluding zero modulo 17. When 17 is absent the table imposes no such restriction.

| $d$ | $Q$ | $c$ | $w$ |
| --- | ---: | ---: | ---: |
| 0–3 | 7,429 | 1 | 2,258,416 |
| 4 | 7,429 | 2 | 1,129,208 |
| 5 | 7,429 | 16 | 141,151 |
| 6 | 323 | 100 | 22,610 |
| 7 | 323 | 581 | 3,876 |
| 8 | 19 | 3,481 | 646 |
| 9 | 19 | 19,725 | 114 |
| 10 | 1 | 118,346 | 19 |
| 11 | 1 | 749,520 | 3 |
| 12–56 | 1 | 2,248,560 | 1 |

Every $w$ is a multiple of $Q$. The combined shift lies in $[0,MQ)$ and $D+MQ\le Mwc<2^{413}$. Subtracting a block offset preserves all digits used by that row. The [existing order check](skip-half-the-starting-rows-again.md) remains sufficient.

Let $j$ be the last failure count of a group. Its table admits the residues passing the active outside test and having adaptive score at most $j$. When we go down the table, each new $Q$ divides its predecessor. Dropping digits only enlarges the ordinary and square-only sets. A square accepted earlier in the adaptive scan can only lower the score, because the ordinary suffix costs at most the adaptive suffix. The permitted sets of integers therefore grow as the widths shrink.

If $z$ is the next width in units of $M$, or zero at the end, generate **only** the band $[Mz,Mw)$ for this group. Every shorter position needed by a row in the group passes a later band's weaker test. The bands are disjoint. If $A$ residues pass in one full period, at most

$$
 A\left(\frac{w}{Q}-\left\lfloor\frac{z}{Q}\right\rfloor\right)
$$

positions are charged to the band. This pays for all of the first period even when the lower endpoint cuts across it.

The [adaptive score recurrence](let-each-row-choose-its-direction.md) uses the local counts above, and a multiplier of 16 when 17 is active. The giant list uses the [same failure tails](tilted-phases.md). If $G$ is the rounded upper bound on the number of rows reaching the group, the charge is $(c-c_{\rm previous})G$, starting with previous count zero. These positive increments avoid subtracting one upper bound from another to estimate a group size. The two lists cost at most about $2^{401.404177}$ shared entries and $2^{402.086597}$ giant entries.

## Generating both lists

Scanning a whole period at the finest precision would cost more than the claimed list bound. Instead, visit the Chinese remainder digits in descending prime order, keeping the remaining score budget and whether the scan still seeks a pivot. Precompute lists of allowed digits for each state and for whether the budget is zero. Every visited prefix extends to a valid word, because each remaining digit can be chosen at zero cost. Each internal node has at least ten children, including when a square is required. The ten bands together have fewer than $2^{397}$ accepted words before period repetitions. The count of traversed edges is at most $10/9$ times the word count.

Each edge takes one modular product using a precomputed power for the ordinary increment or the wrap. Starting the translated period and advancing along it take at most one more product per charged position, including discarded leading positions. The implementation uses 565 CRT inverses, one inverse of the common power base, and 183,884 setup powers for the ten bands. The [direct row generator](tilted-direct.md) also needs four sets of CRT constants, with 470 inversions in total, plus the 16 inverses and 256 map evaluations for the shared outside lookup at 17.

To preserve the one-product sign walk, fix the precision from $a$ before expanding any signs. For a signed local representative $b\equiv C\pmod{r^2}$ set

$$
u=\frac{b^2-4atN}{r^2}\left((m/r)^2\right)^{-1}\bmod r^2.
$$

At a good lifted coordinate impose $F\equiv b-L(ug+\eta)\pmod{r^4}$, where $g=(48b)^{-1}\bmod r^2$. Replacing $b$ by $b+r^2e$ changes the correction by $r^2e$ modulo $r^4$, so the resulting digit of $F$ is independent of the representative. At a failed coordinate any lift is allowed. At 17 the fixed forbidden digit is used only when active. These choices leave the sign walks unchanged. The setup still needs at most four powers per moving bit per group and one per nonempty walk. Each further initial giant power costs one modular product, as does each extra block after precomputing the block multipliers.

Sorting, multipoint evaluation, gcds and recovery remain separate costs. All shared exponents are below the checked order limit, so each giant can match at most one shared exponent per unknown prime. Shorter rows can match shared powers beyond their own blocks. A proper gcd still splits the input. A hit modulo the entire product must be decoded, checked against the original interval and tested by the weighted quadratic.

## Small replay

We chose $N=2,699,549,536,116,269$ to exercise the translated center at 7 on a reflected row. With $P=2^{26}$ and $m=77$, the product-only run recovered $49,660,561$ and $54,360,029$. Its valid trace was

$$
16p+4q=1,012,009,092=-(-2,148,384,948+24\cdot77^2\cdot7,986).
$$

The index 7,986 is $-1\bmod49$ and $13\bmod17$. The run produced 32 rows, used 16 products inside the sign walks and generated 6,580 shared powers and 56 giant powers. It paid for 854 discarded leading positions, 18,326 order checks and 368,480 pairwise gcds. Four additional padded hits gave proper gcds outside the original trace interval.

[Lean](../PrimeFactors/TiltedLifted.lean) checks the second-digit identities, local counts, score monotonicity, placement and band inequalities, and fixed schedule arithmetic. The failure tails retain their earlier analytic assumptions and integer evaluation. The [experiment](../experiments/tilted_lifted.py) recomputes the price and the [bounded example](../benchmarks/tilted-lifted.json). The [tests](../tests/test_tilted_lifted.py) compare the sparse walk against a dense union on the small case. Run `python3 -m experiments.tilted_lifted`.
