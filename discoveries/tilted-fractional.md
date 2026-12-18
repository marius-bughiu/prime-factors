# Share a table without paying for whole periods

The [second-digit search](tilted-lifted.md) kept a different set of prime digits for each group of rows. A single stronger test now works across all groups, even when one full period is much longer than the entire search interval. Two observations make this possible.

* A row in the group allowing three failed tests can skip three tests, even when all of them would have worked.
* Moving four tests together lets us select one translation that makes the shorter intervals cheap to represent.

For a 2,048-bit product of two 1,024-bit primes the combined table bound drops **3.91%**, from about $2^{402.785366}$ to $2^{402.727783}$ entries. The only input beyond the size promise is the product. The search remains far beyond practical reach.

## Drop whole shift constraints

Keep the [60-prime modulus](skip-half-the-starting-rows-again.md), stride $L=24m^2$, last index $D=2H-2$ and existing product $M$ of 56 test primes. Test the second digit at 19, 23, 29, 31 and 37. Use the [outside shift at 17](tilted-outside.md). The common period is

$$
T=M Q,\qquad Q=17\cdot19\cdot23\cdot29\cdot31\cdot37=247,110,827.
$$

At the three lifted primes congruent to 3 modulo 4 use the negative alternate translation. At 29 and 37 keep the positive one. Here the center 1 is already covered by the square units, while the center 0 still loses $r-1$ lifts. For 29, 31 and 37 the ordinary tests admit 610, 684 and 1,000 digits respectively. A good coordinate has the [same public second-digit proof](tilted-lifted.md) in each case.

Let a row have $d$ genuine failures, meaning selected primes dividing the first weight $a$. If its group ends at $j$, mark those $d$ coordinates and **exactly $j-d$ others**. For example, a row with no failures in the 0–3 group deliberately drops three tests. The marked set depends only on public data. The implementation preferentially drops large digit moduli. Recompute the [reflection pivot](let-each-row-choose-its-direction.md) as the first unmarked eligible prime in descending order. If none survives, keep the forward direction. Every unmarked digit passes its ordinary test at the true position, and the new pivot passes its square-only test. The adaptive score is at most $j$ by the same argument as for actual failures. A marked prime may itself stop the public scan early, which can only relax the remaining tests.

The full table still scores all 56 digits. The row now needs a shift only modulo $J$, the product of the unmarked digit moduli and 17. The smallest $j$ digit moduli have product $B_j$, so $JB_j\le T$. For example $B_3=43\cdot47\cdot53=107,113$. The lifted primes have moved above 311 when ranked by digit modulus. At the final group every internal digit is marked and $J=17$.

Only the extra shift factors are removed. The original signed label modulo $L$ remains intact at every prime, including the marked primes. In the [one-product sign walk](tilted-direct.md), normalize the combined label modulo $LJ$. Project the CRT basis to this divisor of $LT$ and use the new pivot before splitting the walks. Each unmarked coordinate retains the lifted label rule and every marked coordinate keeps the original digit modulo $r^2$. The new common translation below contributes a fixed additional term before initializing each walk. The pivot, modulus and translation stay constant throughout a walk, so each subsequent update still takes one modular product.

## Fit a row into its blocks

Write $W=Mw$ for the capacity of one block and $c$ for the number of blocks. The combined shift lies in $[0,J)$, so an index after translation is below $D+J$. For $c=1$ it suffices to have $WB_j\ge DB_j+T$. For $c>1$ take

$$
U=J\left\lfloor\frac{W}{J}\right\rfloor,\qquad
WcB_j\ge DB_j+(c+1)T.
$$

Since $W-U<J$, this gives $D+J\le cU$. Subtracting a multiple of $U$ preserves every constrained digit. Division by $U$ therefore assigns the true position to a block below $c$ with remainder below $W$ and score at most $j$. Marked digits need no preservation. Adjacent blocks can overlap, so the same true position may be found twice.

| Failures | Blocks $c$ | Capacity $w$ in units of $M$ |
| --- | ---: | ---: |
| 0–3 | 1 | 2,250,866 |
| 4 | 2 | 1,124,338 |
| 5 | 14 | 160,613 |
| 6 | 96 | 23,423 |
| 7 | 577 | 3,897 |
| 8 | 3,465 | 649 |
| 9 | 19,219 | 117 |
| 10 | 112,428 | 20 |
| 11 | 749,520 | 3 |
| 12–56 | 2,248,559 | 1 |

Every $cW$ stays below $2^{413}$. This keeps the earlier order check and its fallback. Each marked pattern determines its block multiplier. At most $10\cdot2^{56}$ pattern and group combinations need one setup power each, and a row takes one product per additional block. The [existing upper bounds on failure counts](tilted-phases.md) price the increments of $c$ at the **start** of each group. This gives fewer than $2^{402.058}$ giant entries.

## Place a shared list inside a fraction of a period

Four primes that cannot be reflection pivots give a convenient final group of digits,

$$
K=293\cdot281\cdot277\cdot269=6,134,878,829,\qquad R=T/K.
$$

Since these four primes are all 1 modulo 4, their ordinary misses simply add to the score on the other digits. Choose one translation $\theta\bmod K$ for the entire table. At each unmarked prime dividing $K$, add $\theta$ to the shift for the row. When scoring a table position $y$ at those four primes, inspect $y-\theta$. All other tests are unchanged. In particular the outside condition $y\not\equiv0\pmod{17}$ remains in force.

A prefix is a residue $u\in[0,R)$ with the outside test satisfied. The four remaining digits together give a suffix $z\bmod K$. Let $W(u,z)$ be the width assigned to their combined score. The widths decrease with score, so a true block remainder with score at most $j$ is covered. For a fixed $u$, positions have the form $y=u+Ri$ with $i\ge0$. At each $i$, as $\theta$ ranges over the $K$ choices, $z=(y-\theta)\bmod K$ visits every suffix exactly once. A given $z$ allows at most $W(u,z)/R+1$ such indices.

Sum over every prefix, then divide by $K$. Some **single** phase has at most

$$
\left\lceil\frac{\sum_s A_s w(s)}{Q}\right\rceil + \frac{16T}{17K}
$$

shared entries, where $A_s$ counts the exact score $s$ in a full period, including the outside test. The additive term is one per prefix. There are fewer than $2^{388}$ prefixes. The full bound for the shared list is about $2^{401.300}$ entries.

## Find the phase and generate the list

The phase can be chosen deterministically. Each prefix has a score $s$. Partition the suffixes into five sets by ordinary miss count $t=0,\ldots,4$. For each pair $(s,t)$, the allowed indices start at zero and end just before $\lceil(W(s+t)-u)/R\rceil$. There are at most two lengths per pair. Tally a histogram by $uR^{-1}\bmod K$, the length and $t$. This takes five updates per prefix.

For each $t$, store the sorted residues $zR^{-1}\bmod K$ of its suffixes. A phase query counts the hits in a cyclic interval beginning at $(u-\theta)R^{-1}\bmod K$ with the recorded length. Count complete cycles and use binary searches for the rest. There are at most $57\cdot5\cdot2K$ histogram bins and $K$ candidate phases. Even direct evaluation uses fewer than $2^{75}$ interval queries. The suffix lists together hold $K$ positions. Precomputed cumulative counts can replace the binary searches.

After choosing a minimizing phase, traverse the prefixes once more and use the sorted lists to jump to each admitted index. Neither pass scans the full period. A mixed-radix CRT traversal updates each prefix with one modular product per edge after precomputing ordinary and wrap increments. All prefix alphabets have at least 16 digits. Thus each traversal has at most $16/15$ times as many edges as leaves. For the common power base $v$, precompute $v^{Ri}$ up to the largest index needed, fewer than $2^{26}$ positions here. Each emitted power $v^{u+Ri}$ then takes one product from $v^u$. The list bound counts entries. Sorting, multipoint evaluation, gcds, decoding and the construction costs above remain separate.

## A repeated hit on a small product

We chose $N=2,700,447,597,701,393$ to demonstrate overlap. The replay starts with $P=2^{26}$, $m=385$, a second digit at 7, an outside test at 17 and a choice of phase modulo 5. The five phases give 6,475, 6,461, 6,468, 6,466 and 6,463 shared positions. The search chooses phase one. It generates 96 rows, deliberately drops 48 extra coordinates, and tests 120 giant entries against 6,461 shared powers. It uses 9,625 order gcds and 775,320 pairwise gcds.

For the reflected row with $a=t=110$, the tests at 5 and 11 fail. The remaining period is $7^2\cdot17=833$. The block capacity is 1,540, so the step rounds down to 833. Both $912$ and $833+79$ give the same full-modulus collision,

$$
110(p+q)=-(-14,688,602,940+24\cdot385^2\cdot912)=11,444,254,140.
$$

Solving the weighted quadratic recovers $49,660,561$ and $54,378,113$. The replay recomputes shifts independently from every public row and uses direct powering for its small checks.

[Lean](../PrimeFactors/TiltedFractional.lean) checks padding, the recomputed pivot rule, the product and step bounds, the common-phase averaging argument, local counts and fixed price arithmetic. The failure tails and CRT assembly retain their separate arguments. The [experiment](../experiments/tilted_fractional.py) prices the schedule without building the full tables and replays the [fixture](../benchmarks/tilted-fractional.json). The [tests](../tests/test_tilted_fractional.py) compare every phase with dense enumeration on smaller periods and check all failure subsets on a four-prime model. Run `python3 -m experiments.tilted_fractional`.
