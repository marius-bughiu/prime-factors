# Ten alternative directions for a difficult row

The [earlier tilted search](tilting-the-factor-sum.md) chooses two weights for each possible remainder of the smaller factor. A prime dividing both weights can disable a local test. Simply asking for a second short pair can fail because [every nearby direction can have the same defect](when-every-short-direction-has-common-factors.md).

There is a useful choice. Either the original row already fits into one fifth of the usual coefficient bounds, or ten public alternatives suffice to bring seven or more failed tests down to at most four. The alternatives may need up to seven times the usual bounds.

On the [ordered schedule](one-seventh-of-the-folded-table-budget.md), changing only rows with ten or more failures lowers the certified record count by **0.03817%**, from about $2^{403.96120}$ to $2^{403.96065}$. The improvement is small after charging every replacement before merging. It is a comparison against that specific schedule. It does not improve the newer unordered search, and records are not a runtime estimate.

## Constructing the alternatives

Use the squarefree modulus $m=307\#/6$, $M=12m$, $P=2^{1024}$, $S=\lfloor\sqrt N\rfloor$ and the usual $K=\lfloor\sqrt{36000m/293}\rfloor$. Assume $2^{2047}\le N<P^2$ and $N$ coprime to $M$. The public remainder $j$ determines $s$ by $Ns=j^2$ modulo $m$ and $Ns=-1$ modulo 12. Write the original direction as $(a,t)$ with $t=sa+Mz$. Take a reduced continued-fraction convergent so that $a,z$ are coprime. Equivalently, divide both lattice coordinates by their common divisor before selecting the original row.

Choose $xa+yz=1$ by the extended Euclidean algorithm. Then $b=-y$ and $u=sb+Mx$ give $au-tb=M$. Every pair $(b+ha,u+ht)$ satisfies the same congruence as the original direction.

Normalize each pair by the linear map

$$
(A,B)\longmapsto \left(\frac A K,\frac{(K+1)(PB-SA)}{PM}\right).
$$

The normalized determinant is $(K+1)/K\le6/5$. Let $\lambda$ be the larger absolute coordinate of the normalized original pair. It is at most one. For $\lambda\le1/5$ keep the original and use the smaller box. Otherwise call its dominant coordinate $v$ and the corresponding companion coordinate $w$. Set $k=-\lfloor w/v\rfloor-5$ and take $h=k,\ldots,k+9$. All ten shifted dominant coordinates have magnitude at most $5\lambda$. The determinant bounds the other coordinate by

$$
\frac{6}{5\lambda}+5\lambda\le7,
$$

since $(5\lambda-1)(1-\lambda)\ge0$ and $\lambda\ge1/5$.

Take the 56 primes from 19 through 307. Each divides $M$ exactly once. If such a prime divides $a$, it divides $t$ too. It cannot divide a shifted first coordinate because it would divide the second as well, forcing its square to divide $M$. In particular, if the original has any failure, no shifted first coordinate is zero. Negate both coordinates when necessary to make the first one positive.

Every other selected prime divides at most one of the ten first coordinates. Otherwise it divides a nonzero difference of indices of magnitude at most nine. Seven original failures therefore leave at most 49 incidences among ten shifts. At least one shift has four or fewer failures. This construction needs neither unknown prime.

[Lean](../PrimeFactors/TiltedShears.lean) checks the Bézout construction, the normalized window argument and the incidence bound. The coordinate change, integer budgets and schedule comparison here are separate calculations.

## Charging for replacements

Let $G_j$ and $F_j$ be the earlier [smoothed tail bounds](smoothing-the-tilted-row-count.md) with the $129/64$ prefix coefficient, respectively after merging and before merging. Retain the original table widths $w_j$ and chunk counts $c_j$. Trigger the split at ten failures. Use the same width formula as before with $K$ and $PM/(K+1)$ both scaled by $1/5$ or 7, rounding each coefficient bound down. The caps, centers and lengths are common to each branch. The [period schedule](../experiments/tilted_trace_schedule.py) includes the usual padding for CRT translations.

| Box | Padded periods |
|---|---:|
| Original | 2,410,320 |
| One fifth | 482,065 |
| Sevenfold | 16,872,231 |

Keep $c_j$ for $j<10$. For $j\ge10$ charge $c'_j=\max(c_9,\lceil482065/w_j\rceil)$. This monotone upper bound lets the earlier tail summation pay $G_0c'_0+\sum_{j>0}G_j(c'_j-c'_{j-1})$. A shorter row stays merged because the branch and new center are determined by the weights and original residue. A replacement can separate rows that were previously identical, so charge all $F_{10}$ raw lanes up to seven chunks each. The level-four width is 2,410,320 periods. Each chunk translates the giant into the existing table, so its baby indices stay within the original order check.

The scan of all original lanes and its setup still apply. In addition, per heavy raw lane allow a normalized size test and, if replaced, one extended gcd, one centering quotient, ten shifted pairs, up to 560 local divisibility tests, one new residue and center, and up to seven translated entries. Those setup operations are distinct from the record comparison. No large tables were constructed.

## Small replay

Run `python3 -m experiments.tilted_shears`. The [control](../experiments/tilted_shears.py) uses only $N=2{,}119{,}867$, $P=2048$ and $m=19\cdot23$ to search. With only two local primes it triggers at one failure and requires zero afterward. All 396 public lanes were checked. It shifted 56 lanes, trying 560 alternatives and running 1,912 local tests including the original pairs. The 396 direct trace gcds recovered 1,051 and 2,017.

The input was selected to exercise an actual replacement. The smaller factor has remainder 177. Its original weights $(57,57)$ lost the test at 19. The new pair $(79,-13)$ passes both tests and gives $79\cdot1051-13\cdot2017=56808$, exactly the new center. This small control exercises the direction and collision rules. It does not materialize the full nested sieve.
