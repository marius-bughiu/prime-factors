# Counting the circle in columns and diagonals

At $D=2^{48}-17$, there are exactly **110,534,950,554,649** positive integer pairs $a<b$ with $a^2+b^2\le D$. Switching from columns to diagonals near $a=b$ reduced the number of integer square roots scanned from **4,913,932 to 2,988,786**. The exact count took 0.247 seconds, down from 0.328 seconds. This matters because the change in the count at certain semiprimes reveals one bit about the sum of their prime factors. A full count at a 2,048-bit cutoff still requires work proportional to its square root with this method. [Counting theorem](../PrimeFactors/WedgeTwoCharts.lean) · [Connection to the factor-sum bit](../PrimeFactors/DivisorPrefixModFour.lean)

## Three pieces of the disk

Write $W(D)$ for the count above. Let $R=\lfloor\sqrt D\rfloor$, $h=\lfloor\sqrt{D/2}\rfloor$, and $C=\lfloor\sqrt{2D}\rfloor$. Choose a column $B$ between $h$ and $R$, inclusive. On the line $b=B$, the largest nonnegative $a$ allowed by the disk is $A=\lfloor\sqrt{D-B^2}\rfloor$. Put $K=A+B$. The vertical line $b=B$ and diagonal $a+b=K$ divide the wedge into three pieces. [Partition proof](../PrimeFactors/WedgeTwoCharts.lean)

| Piece | How its points are counted |
|---|---|
| $b\le B$ and $a+b\le K$ | Every such wedge point lies in the disk. Column $b$ contains $\min(b-1,K-b)$ points. These column heights form two arithmetic progressions, so their sum takes a fixed number of operations. |
| $b>B$ | Each column through $R$ contributes $\lfloor\sqrt{D-b^2}\rfloor$ points. Every point here has $a+b\le K$. |
| $a+b>K$ | Each diagonal $c=a+b$ through $C$ contributes $\lfloor(\lfloor\sqrt{2D-c^2}\rfloor+(c\bmod2))/2\rfloor$ points. |

The diagonal formula follows from $(b-a)^2=2(a^2+b^2)-c^2$. Along that diagonal, the positive difference $b-a$ has the same parity as $c$. Counting the differences of that parity up to the integer square root gives the last row of the table. [Core arithmetic](../PrimeFactors/WedgeChartCore.lean) · [Diagonal count](../PrimeFactors/WedgeChartDiagonal.lean)

At $D=65$, the best split uses $B=7$ and $K=11$. The core contributes 19 points, the last column contributes one, and the diagonal range is empty. At $D=1{,}105$, $B=29$ and $K=45$. The core contributes 364 points, four outer columns contribute 39, and diagonals 46 and 47 contribute four and one. The total is 408. The tests check all three pieces separately for every legal split through $D=256$. They check the full count and the best scan length for every $D$ from 0 through 4,096. [Receipts](../benchmarks/two-chart-circle.json) · [Independent enumeration](../tests/test_two_chart_circle.py)

## Choosing the split

The number of scanned roots is exactly $R-B+C-K$. Minimizing it amounts to maximizing $2B+\lfloor\sqrt{D-B^2}\rfloor$. Lean proves that it suffices to check $\lfloor\sqrt{4D/5}\rfloor$ and the next integer, capped at $R$. The implementation chooses the lower of these two on a tie. At $D=4$, checking the second candidate saves the only scan. This optimum concerns the number of scanned roots among all choices of $B$ in this partition. [Exact minimum and controls](../PrimeFactors/WedgeChartBudget.lean)

The optimal scan length is $(1+\sqrt2-\sqrt5)\sqrt D+O(1)$, about $0.17815\sqrt D$ scanned roots. For $R\ge10{,}000{,}000$, Lean bounds it strictly between 17.814% and 17.816% of $R$. For every $D\ge2^{2047}$ the ordinary column scan lies between 29.288% and 29.294% of $R$. The two-chart method therefore saves about 39.2% of the scanned roots at full size. It also uses four or five roots to set up the two ranges, compared with two for ordinary columns. Each diagonal requires a parity adjustment after its root. [Full-size bounds](../PrimeFactors/WedgeChartBudget.lean) · [Column baseline](../PrimeFactors/WedgeColumns.lean)

## Timings against both geometric baselines

| $D$ | Direct rows, roots / seconds | Outer columns, roots / seconds | Columns and diagonals, roots / seconds |
|---|---:|---:|---:|
| $2^{40}-17$ | 741,455 / 0.049060 | 307,120 / 0.020726 | 186,798 / 0.015456 |
| $2^{48}-17$ | 11,863,283 / 0.820225 | 4,913,932 / 0.328197 | 2,988,786 / 0.247457 |

Root counts in the table cover the scans. Timings include setup and the complete count. They are median CPU seconds on arm64 with Python 3.9.6, over seven runs at 40 bits and five at 48 bits. The column and two-chart methods ran in alternating order. Direct rows were timed separately on the same host. The three methods returned identical integers at both cutoffs. The two-chart method was 1.34 times as fast as outer columns at 40 bits and 1.33 times as fast at 48 bits. Run `python3 -m experiments.two_chart_circle --timings 48 --repeats 5` to repeat the comparison with outer columns. [Timing program](../experiments/two_chart_circle.py) · [Direct row and column implementations](../experiments/grouped_circle_count.py)

## How far the disk reaches in another direction

The score $2B+A$ asks how far an integer point reaches in one direction. For the full disk, take any integers $u,v$ with $\gcd(u,v)=1$, put $m=u^2+v^2$, and let $H=\lfloor\sqrt{mD}\rfloor$. If $m^2\le4(2H-1)$, the maximum of $ux+vy$ is either $H$ or $H-1$. One test at $H$ decides which. On that line, the transverse coordinate $vx-uy$ lies in one residue class modulo $m$. If the member $t$ nearest zero satisfies $H^2+t^2\le mD$, the line meets the disk. The hypothesis holds whenever $H\ge5$ and $m^3\le32D$. At $D\ge2^{2047}$ it covers every primitive direction with $m\le2^{684}$. [Directional maximum and hypotheses](../PrimeFactors/DiskDirectionalSupport.lean)

A level can touch the disk strictly inside its boundary. At $D=23$ in direction $(3,1)$, $(4,2)$ attains the maximum level 14 and has squared distance 20. No integer point has squared distance exactly 23. The test for the outer shell requires equality with $D$. [Disk and shell criteria, with examples](../PrimeFactors/DiskDirectionalSupport.lean)

Sariel Har-Peled's 1998 algorithm constructs the entire convex hull of the integer points in a convex body of diameter $d$. Its running time is $O(v\log d)$ for a hull with $v$ vertices, with a worst-case bound of $O(d^{2/3}\log d)$ that applies to disks. The partition, directional tests, Lean proofs and counting code here were developed in this project. [Har-Peled, *An Output Sensitive Algorithm for Discrete Convex Hulls*](https://sarielhp.org/p/97/dhull/)
